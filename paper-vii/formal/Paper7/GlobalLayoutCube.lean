import Paper7.BooleanMultilinear
import Paper7.GlobalLayoutQuery
import Mathlib.Data.ZMod.Basic

/-! The parity of the full cube sum vanishes on every polynomial below
full degree. For the actual private-sign OR of conjunctions the parity
of the number of rejecting inputs is one. -/
noncomputable section
namespace Paper7.GlobalLayout.Cube
open Finset MvPolynomial BooleanSection
open scoped BigOperators Classical
abbrev F:=ZMod 2
abbrev P (A:Type):=MvPolynomial A F
def value {A:Type} (p:P A) (x:A→Bool):F:=eval (fun j=>bitValue (x j)) p

variable {A:Type} [Fintype A] [DecidableEq A]
omit [DecidableEq A] in
theorem missing (d:A→₀ℕ) (low:d.sum (fun _ i=>i)<Fintype.card A):∃i,d i=0:=by
  by_contra yes;push_neg at yes
  have ge:Fintype.card A≤∑a:A,d a:=by
    calc _=∑_:A,1:=by simp
         _≤_:=sum_le_sum (fun i _=>Nat.one_le_iff_ne_zero.mpr (yes i))
  rw [←Finsupp.sum_fintype d (fun _ i=>i) (fun _=>rfl)] at ge
  omega

theorem low_monomial (d:A→₀ℕ) (c:F) (low:d.sum (fun _ i=>i)<Fintype.card A):
    ∑x:A→Bool,value (monomial d c) x=0:=by
  obtain ⟨i,zero⟩:=missing d low
  simp only [value,eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),←mul_sum]
  rw [←Fintype.prod_sum (fun (j:A) (b:Bool)=>(bitValue (R:=F) b)^(d j))]
  have vanish:(∑b:Bool,(bitValue (R:=F) b)^(d i))=0:=by rw [zero,Fintype.sum_bool];decide
  rw [prod_eq_zero (mem_univ i) vanish,mul_zero]

theorem lower (p:P A) (all:∑x:A→Bool,value p x≠0):Fintype.card A≤p.totalDegree:=by
  by_contra! low;apply all
  conv_lhs=>arg 2;ext x;rw [←p.support_sum_monomial_coeff];unfold value;rw [map_sum]
  rw [sum_comm];apply sum_eq_zero;intro d hd
  exact low_monomial d _ ((le_totalDegree hd).trans_lt low)

variable {m K:ℕ}
def wins (x:Query.Address m K→Bool):Prop:=∃i,∀j,x (i,j)=true
def rejects (x:Query.Address m K→Bool):F:=if wins x then 0 else 1

theorem rows (x:Query.Address m K→Bool):
    rejects x=∏i:Fin m,(1-∏j:Fin K,bitValue (R:=F) (x (i,j))):=by
  have row (i:Fin m):(∏j:Fin K,bitValue (R:=F) (x (i,j)))=if ∀j,x (i,j)=true then 1 else 0:=by
    split
    · rename_i h;simp [h,bitValue]
    · rename_i h;push_neg at h;obtain ⟨j,hj⟩:=h
      exact prod_eq_zero (mem_univ j) (by simp [bitValue,hj])
  simp_rw [row];unfold rejects;split
  · rename_i h;obtain ⟨i,hi⟩:=h;symm;exact prod_eq_zero (mem_univ i) (by simp [hi])
  · rename_i h;symm;apply prod_eq_one;intro i _;simp [show ¬∀j,x (i,j)=true from fun r=>h ⟨i,r⟩]

theorem rowSum (K:ℕ) (nonempty:0<K):
    ∑x:Fin K→Bool,(1-∏j:Fin K,bitValue (R:=F) (x j))=1:=by
  rw [sum_sub_distrib,←Fintype.prod_sum (fun (_:Fin K) (b:Bool)=>bitValue (R:=F) b)]
  have two_eq:(2:F)=0:=by decide
  simp [bitValue,Nat.cast_pow,two_eq,nonempty.ne']

theorem odd (nonempty:0<K):∑x:Query.Address m K→Bool,rejects x=1:=by
  simp_rw [rows]
  let e:=Equiv.curry (Fin m) (Fin K) Bool
  rw [←e.symm.sum_comp (fun x=>∏i:Fin m,(1-∏j:Fin K,bitValue (R:=F) (x (i,j))))]
  change ∑x:Fin m→Fin K→Bool,∏i:Fin m,(1-∏j:Fin K,bitValue (R:=F) (x i j))=1
  rw [←Fintype.prod_sum (fun (_:Fin m) (x:Fin K→Bool)=>1-∏j,bitValue (R:=F) (x j))]
  simp [rowSum _ nonempty]

theorem full (nonempty:0<K) (p:P (Query.Address m K)) (exact_:∀x,value p x=rejects x):
    m*K≤p.totalDegree:=by
  simpa using lower p (by simp_rw [exact_];rw [odd nonempty];decide)

end Paper7.GlobalLayout.Cube
#print axioms Paper7.GlobalLayout.Cube.full
