import Paper7.AlgebraPositiveRectangles
import Paper7.AlgebraFourierProtocol

/-! Variable-depth deterministic interactive protocols on actual
ordinary Hamiltonian availability inputs. A single common positive
distribution is used at every spatial partition. -/

namespace Paper7.PositiveProtocol
open PositiveRectangles TourSampling FourierProtocol Finset MainAverage
open scoped Classical BigOperators
variable {X Y:Type} {n:ℕ}

def length : Tree X Y→X→Y→ℕ
  | .leaf _,_,_=>0
  | .alice a l r,x,y=>1+(if a x then length l x y else length r x y)
  | .bob b l r,x,y=>1+(if b y then length l x y else length r x y)

variable (C:Arc n→Bool)
abbrev Protocol (n:ℕ):=Tree (Arc n→Bool) (Arc n→Bool)

def time (T:Protocol n) (p:Cycle n) := length T (localData C true p) (localData C false p)

def diagonal (T:Protocol n) (s:Finset (Cycle n)) := ∀p∈s,T.eval (localData C true p) (localData C false p)=true
def cross (T:Protocol n) (s:Finset (Cycle n)) := ∀p∈s,∀q∈s,
    T.eval (localData C true p) (localData C false q)=true→Accept (localData C true p) (localData C false q)

theorem split_cost (s:Finset (Cycle n)) (b:Cycle n→Bool) (d l:ℕ)
    (hi:∀v:Bool,2^d*(s.filter (fun p=>b p=v)).card≤2^l*(n+1).factorial) :
    2^d*s.card≤2^(l+1)*(n+1).factorial := by
  have total:s.card=(s.filter (fun p=>b p=false)).card+(s.filter (fun p=>b p=true)).card:=by
    have e:=card_eq_sum_card_fiberwise (s:=s) (t:=univ) (f:=b) (fun _ _=>mem_univ _)
    simpa only [Fintype.sum_bool,add_comm] using e
  rw [total,mul_add,pow_succ,mul_comm (2^l) 2,mul_assoc,two_mul]
  exact Nat.add_le_add (hi false) (hi true)

theorem short_slice (T:Protocol n) (l k d:ℕ) (s:Finset (Cycle n))
    (yes:diagonal C T s) (rectangle:cross C T s) (fast:∀p∈s,time C T p≤l)
    (sz:∀p∈s,(tails C p).card=k) (central:d≤k ∧ d≤n+1-k) :
    2^d*s.card≤2^l*(n+1).factorial := by
  induction T generalizing l s with
  | leaf b=>
    have r:∀p∈s,∀q∈s,Accept (localData C true p) (localData C false q):=fun p hp q hq=>rectangle _ hp _ hq (yes _ hq)
    exact (central_bound C s k d central sz r).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  | alice ask lft rgt il ir=>
    cases l with
    | zero=>
      have empty:s=∅:=by apply eq_empty_iff_forall_notMem.mpr;intro p hp;have z:=fast p hp;change 1+_≤0 at z;omega
      simp [empty]
    | succ l=>
      let b:=fun p=>ask (localData C true p)
      apply split_cost s b d l
      intro side
      let z:=s.filter (fun p=>b p=side)
      have choose (p:Cycle n) (hp:p∈z):ask (localData C true p)=side:=(mem_filter.mp hp).2
      cases side with
      | false=>
        apply ir l z
        · intro p hp;simpa only [Tree.eval,choose p hp,Bool.false_eq_true,if_false] using yes p (mem_filter.mp hp).1
        · intro p hp q hq good;apply rectangle p (mem_filter.mp hp).1 q (mem_filter.mp hq).1;simpa only [Tree.eval,choose p hp,Bool.false_eq_true,if_false] using good
        · intro p hp;have z:=fast p (mem_filter.mp hp).1;simp [time,length,choose p hp] at z ⊢;omega
        · intro p hp;exact sz p (mem_filter.mp hp).1
      | true=>
        apply il l z
        · intro p hp;simpa only [Tree.eval,choose p hp,if_true] using yes p (mem_filter.mp hp).1
        · intro p hp q hq good;apply rectangle p (mem_filter.mp hp).1 q (mem_filter.mp hq).1;simpa only [Tree.eval,choose p hp,if_true] using good
        · intro p hp;have z:=fast p (mem_filter.mp hp).1;simp [time,length,choose p hp] at z ⊢;omega
        · intro p hp;exact sz p (mem_filter.mp hp).1
  | bob ask lft rgt il ir=>
    cases l with
    | zero=>
      have empty:s=∅:=by apply eq_empty_iff_forall_notMem.mpr;intro p hp;have z:=fast p hp;change 1+_≤0 at z;omega
      simp [empty]
    | succ l=>
      let b:=fun p=>ask (localData C false p)
      apply split_cost s b d l
      intro side
      let z:=s.filter (fun p=>b p=side)
      have choose (p:Cycle n) (hp:p∈z):ask (localData C false p)=side:=(mem_filter.mp hp).2
      cases side with
      | false=>
        apply ir l z
        · intro p hp;simpa only [Tree.eval,choose p hp,Bool.false_eq_true,if_false] using yes p (mem_filter.mp hp).1
        · intro p hp q hq good;apply rectangle p (mem_filter.mp hp).1 q (mem_filter.mp hq).1;simpa only [Tree.eval,choose q hq,Bool.false_eq_true,if_false] using good
        · intro p hp;have z:=fast p (mem_filter.mp hp).1;simp [time,length,choose p hp] at z ⊢;omega
        · intro p hp;exact sz p (mem_filter.mp hp).1
      | true=>
        apply il l z
        · intro p hp;simpa only [Tree.eval,choose p hp,if_true] using yes p (mem_filter.mp hp).1
        · intro p hp q hq good;apply rectangle p (mem_filter.mp hp).1 q (mem_filter.mp hq).1;simpa only [Tree.eval,choose q hq,if_true] using good
        · intro p hp;have z:=fast p (mem_filter.mp hp).1;simp [time,length,choose p hp] at z ⊢;omega
        · intro p hp;exact sz p (mem_filter.mp hp).1

def band (p:Cycle n) (d:ℕ) := d≤(tails C p).card ∧ d≤n+1-(tails C p).card
noncomputable def centralFast (T:Protocol n) (l d:ℕ) :=
  univ.filter (fun p:Cycle n=>time C T p≤l ∧band C p d)

theorem short_central (T:Protocol n) (l d:ℕ)
    (correct:∀p q,T.eval (localData C true p) (localData C false q)=true↔Accept (localData C true p) (localData C false q)) :
    2^d*(centralFast C T l d).card≤(n+2)*2^l*(n+1).factorial := by
  let E:=centralFast C T l d
  let z:=fun p:Cycle n=>(tails C p).card
  have cov:∀p∈E,z p∈range (n+2):=by intro p _;apply mem_range.mpr;exact Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin _))
  have hh:=card_eq_sum_card_fiberwise cov
  change 2^d*E.card≤_
  rw [hh,mul_sum]
  calc
    _≤∑_k∈range (n+2),2^l*(n+1).factorial := by
      apply sum_le_sum;intro k _
      let S:=E.filter (fun p=>z p=k)
      by_cases ok:S.Nonempty
      · obtain ⟨u,hu⟩:=ok;have member:=mem_filter.mp hu
        have ck:=((mem_filter.mp member.1).2.2:band C u d)
        have eq:z u=k:=member.2
        change d≤z u ∧d≤n+1-z u at ck;rw [eq] at ck
        apply short_slice C T l k d S _ _ _ _ ck
        · intro p hp;apply (correct p p).mpr;exact PositiveRectangles.yes C p
        · intro p _ q _;exact (correct p q).mp
        · intro p hp;exact (mem_filter.mp (mem_filter.mp hp).1).2.1
        · intro p hp;exact (mem_filter.mp hp).2
      · have e:S=∅:=not_nonempty_iff_eq_empty.mp ok
        change 2^d*S.card≤_;simp [e]
    _=_ := by simp [Nat.mul_assoc]

#print axioms short_slice
#print axioms short_central
end Paper7.PositiveProtocol
