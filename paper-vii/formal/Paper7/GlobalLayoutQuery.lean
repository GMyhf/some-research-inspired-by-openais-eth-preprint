import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An adaptive algorithm queries named private bit positions. The set of
visited bits is taken from its actual execution, even when some positions
are queried several times. The pairing argument uses the same control
tree and differs at one physically named bit. -/
namespace Paper7.GlobalLayout.Query
open Finset
open scoped BigOperators
variable {A:Type} [DecidableEq A]

inductive Tree (A:Type) where
  | done (accept:Bool)
  | ask (a:A) (no yes:Tree A)

def output (x:A→Bool):Tree A→Bool
  | .done y=>y | .ask a no yes=>if x a then output x yes else output x no
def reads (x:A→Bool):Tree A→Finset A
  | .done _=>∅ | .ask a no yes=>insert a (if x a then reads x yes else reads x no)
def hit (x:A→Bool) (c:Tree A) (a:A):ℕ:=if a∈reads x c then 1 else 0
def accepts (x:A→Bool) (c:Tree A):ℕ:=if output x c then 1 else 0

theorem same (c:Tree A) (x y:A→Bool) (agree:∀a∈reads x c,x a=y a):
    output x c=output y c ∧ reads x c=reads y c:=by
  induction c with
  | done=>exact ⟨rfl,rfl⟩
  | ask a no yes ihN ihY=>
    have at_:x a=y a:=agree a (by simp [reads])
    cases h:x a
    · have hy:y a=false:=at_.symm.trans h
      have eq_:=ihN (fun j hj=>agree j (by simp [reads,h,hj]))
      simp only [output,reads,h,hy,Bool.false_eq_true,if_false,eq_.1,eq_.2,and_self]
    · have hy:y a=true:=at_.symm.trans h
      have eq_:=ihY (fun j hj=>agree j (by simp [reads,h,hj]))
      simp only [output,reads,h,hy,if_true,eq_.1,eq_.2,and_self]

theorem hit_same (c:Tree A) (x y:A→Bool) (a:A) (agree:∀j,j≠a→x j=y j):
    hit x c a=hit y c a:=by
  by_cases hx:a∈reads x c
  · by_cases hy:a∈reads y c
    · simp [hit,hx,hy]
    · have e:reads y c=reads x c:=(same c y x (fun j hj=>(agree j (by intro h;exact hy (h ▸ hj))).symm)).2
      exact False.elim (hy (e ▸ hx))
  · have eq_:=same c x y (fun j hj=>agree j (by intro h;exact hx (h ▸ hj)))
    rw [hit,hit,eq_.2]

theorem flip_accept (c:Tree A) (x y:A→Bool) (a:A) (agree:∀j,j≠a→x j=y j):
    accepts y c≤accepts x c+hit x c a:=by
  by_cases h:a∈reads x c
  · unfold accepts;rw [hit,if_pos h];split <;>omega
  · have eq_:=(same c x y (fun j hj=>agree j (by intro e;exact h (e ▸ hj)))).1
    simp [accepts,hit,h,eq_]

/-- Run the shared all-one version until either distinguished address is
read. The run modified only at the other address reaches that same read. -/
theorem cross (c:Tree A) (x xr xj:A→Bool) (r j:A)
    (ar:∀a,a≠r→xr a=x a) (aj:∀a,a≠j→xj a=x a) (mem:j∈reads x c):
    j∈reads xr c ∨ r∈reads xj c:=by
  induction c with
  | done=>simp [reads] at mem
  | ask a no yes ihN ihY=>
    by_cases hr:a=r
    · exact Or.inr (by simp [reads,hr])
    by_cases hj:a=j
    · exact Or.inl (by simp [reads,hj])
    have nr:=ar a hr;have nj:=aj a hj
    cases h:x a
    · simp only [reads,h,Bool.false_eq_true,if_false,mem_insert,Ne.symm hj,false_or] at mem
      rcases ihN mem with m|m <;>simp [reads,nr,nj,h,m]
    · simp only [reads,h,if_true,mem_insert,Ne.symm hj,false_or] at mem
      rcases ihY mem with m|m <;>simp [reads,nr,nj,h,m]

abbrev Address (m K:ℕ):=Fin m×Fin K
abbrev Zeros (m K:ℕ):=Fin m→Fin K
def no {m K:ℕ} (z:Zeros m K) (a:Address m K):Bool:=decide (a.2≠z a.1)
def yes {m K:ℕ} (z:Zeros m K) (i:Fin m) (a:Address m K):Bool:=decide (a.1=i) || no z a

theorem others {m K:ℕ} (z:Zeros m K) (i:Fin m) (a:Address m K) (different:a≠(i,z i)):no z a=yes z i a:=by
  rcases a with ⟨j,r⟩;by_cases e:j=i
  · subst j;have h:r≠z i:=fun h=>different (by rw [h]);simp [no,yes,h]
  · simp [no,yes,e]

def replace {m K:ℕ} (z:Zeros m K) (i:Fin m) (r:Fin K):Zeros m K:=Function.update z i r
theorem replaced {m K:ℕ} (z:Zeros m K) (i:Fin m) (r:Fin K) (a:Address m K) (different:a≠(i,r)):
    no (replace z i r) a=yes z i a:=by
  rcases a with ⟨j,k⟩;by_cases e:j=i
  · subst j;have h:k≠r:=fun h=>different (by rw [h]);simp [no,yes,replace,h]
  · simp [no,yes,replace,e]

theorem coupled {m K:ℕ} (c:Tree (Address m K)) (z:Zeros m K) (i:Fin m):
    accepts (yes z i) c≤accepts (no z) c+hit (no z) c (i,z i):=flip_accept c _ _ _ (others z i)

def work {m K:ℕ} (c:Tree (Address m K)) (z:Zeros m K) (i:Fin m):ℕ:=∑j:Fin K,hit (no z) c (i,j)
def found {m K:ℕ} (c:Tree (Address m K)) (z:Zeros m K) (i:Fin m):ℕ:=hit (no z) c (i,z i)

theorem pair {m K:ℕ} (c:Tree (Address m K)) (z:Zeros m K) (i:Fin m) (r j:Fin K):
    found c (replace z i j) i+(if r=j then found c (replace z i j) i else 0)≤
       hit (no (replace z i r)) c (i,j)+hit (no (replace z i j)) c (i,r):=by
  have at_:replace z i j i=j:=Function.update_self ..
  change hit (no (replace z i j)) c (i,replace z i j i)+(if r=j then hit (no (replace z i j)) c (i,replace z i j i) else 0)≤_
  rw [at_]
  by_cases e:r=j
  · subst r;simp
  · rw [if_neg e,add_zero]
    have eq_:=hit_same c (no (replace z i j)) (yes z i) (i,j) (replaced z i j)
    rw [eq_]
    by_cases h:(i,j)∈reads (yes z i) c
    · obtain hh|hh:=cross c (yes z i) (no (replace z i r)) (no (replace z i j)) (i,r) (i,j) (replaced z i r) (replaced z i j) h
      all_goals simp [hit,h,hh]
    · simp [hit,h]

theorem fibre {m K:ℕ} (c:Tree (Address m K)) (z:Zeros m K) (i:Fin m):
    (K+1)*(∑j:Fin K,found c (replace z i j) i)≤2*∑r:Fin K,work c (replace z i r) i:=by
  have bound:=sum_le_sum (s:=univ) (fun r _=>sum_le_sum (s:=univ) (fun j _=>pair c z i r j))
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  rw [sum_comm (f:=fun r j=>hit (no (replace z i j)) c (i,r))] at bound
  unfold work;simpa only [Nat.add_mul,one_mul,two_mul] using bound

end Paper7.GlobalLayout.Query
#print axioms Paper7.GlobalLayout.Query.fibre
