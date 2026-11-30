import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-! A right occurrence has two real endpoints. The first column
that can take both is selected by a bounded scan; its reservation
preserves the total row and per-cell capacities. -/
namespace Paper7.PermissionExposedFirstFit
open Finset
open scoped BigOperators

abbrev Pair (q:ℕ):=Fin q×Fin q
abbrev Table (q:ℕ):=Fin q→Fin q→ℕ

def charge (e:Pair q) (r:Fin q):ℕ:=(if r=e.1 then 1 else 0)+(if r=e.2 then 1 else 0)
def fits (R:ℕ) (A:Table q) (e:Pair q) (c:Fin q):Prop:=A e.1 c+2≤R ∧ A e.2 c+2≤R
instance (R:ℕ) (A:Table q) (e:Pair q) (c:Fin q):Decidable (fits R A e c):=inferInstanceAs (Decidable (_∧_))
def put (A:Table q) (e:Pair q) (c:Fin q):Table q:=fun r j=> A r j+(if j=c then charge e r else 0)
def first [NeZero q] (R:ℕ) (A:Table q) (e:Pair q):Fin q:=
  ((List.finRange q).find? fun c=>decide (fits R A e c)).getD 0

theorem pick [NeZero q] (R B:ℕ) (A:Table q) (e:Pair q) (room:B+B<(R-1)*q)
    (bound:∀r,∑j:Fin q,A r j≤B):fits R A e (first R A e):=by
  have good:∃c,fits R A e c:=by
    by_contra none
    have heavy (j:Fin q):R-1≤A e.1 j+A e.2 j:=by
      have bad:¬fits R A e j:=fun h=>none ⟨j,h⟩
      dsimp [fits] at bad;omega
    apply Nat.not_lt_of_ge _ room
    calc (R-1)*q = ∑_j:Fin q,(R-1):=by simp [Nat.mul_comm]
         _ ≤ ∑j:Fin q,(A e.1 j+A e.2 j):=sum_le_sum (s:=univ) (fun j _=>heavy j)
         _ = (∑j:Fin q,A e.1 j)+(∑j:Fin q,A e.2 j):=sum_add_distrib
         _ ≤ B+B:=Nat.add_le_add (bound e.1) (bound e.2)
  obtain ⟨c,hc⟩:=good
  unfold first
  generalize e0:(List.finRange q).find? (fun t=>decide (fits R A e t))=opt
  cases opt with
  | none=>
    obtain fail:=List.find?_eq_none.mp e0 c (List.mem_finRange _)
    simp [hc] at fail
  | some j=>
    change fits R A e j
    have hj:decide (fits R A e j)=true:=List.find?_some (p:=fun t:Fin q=>decide (fits R A e t)) e0
    exact of_decide_eq_true hj

theorem sum_put (A:Table q) (e:Pair q) (c r:Fin q):∑j:Fin q,put A e c r j=(∑j:Fin q,A r j)+charge e r:=by
  simp [put,sum_add_distrib]
theorem bounded (R:ℕ) (A:Table q) (e:Pair q) (c:Fin q) (ok:fits R A e c) (old:∀r j,A r j≤R):
    ∀r j,put A e c r j≤R:=by
  intro r j;unfold put charge
  by_cases b:j=c
  · subst j
    have u:=ok.1;have v:=ok.2;have base:=old r c
    by_cases e1:r=e.1 <;> by_cases e2:r=e.2 <;> simp_all <;> omega
  · simpa only [if_neg b,Nat.add_zero] using old r j

def state [NeZero q] (R:ℕ) (es:ℕ→Pair q):ℕ→Table q
  | 0=>fun _ _=>0
  | n+1=>let old:=state R es n;put old (es n) (first R old (es n))
def color [NeZero q] (R:ℕ) (es:ℕ→Pair q) (n:ℕ):Fin q:=first R (state R es n) (es n)
def mass (es:ℕ→Pair q) (n:ℕ) (r:Fin q):ℕ:=((List.range n).map fun i=>charge (es i) r).sum

theorem mass_succ (es:ℕ→Pair q) (n:ℕ) (r:Fin q):mass es (n+1) r=mass es n r+charge (es n) r:=by simp [mass,List.range_succ]
theorem monotone_mass (es:ℕ→Pair q) (r:Fin q):Monotone (fun n=>mass es n r):=by
  apply monotone_nat_of_le_succ;intro n;rw [mass_succ];exact Nat.le_add_right ..
theorem total [NeZero q] (R:ℕ) (es:ℕ→Pair q) (n:ℕ) (r:Fin q):
    ∑j:Fin q,state R es n r j=mass es n r:=by
  induction n with
  | zero=>simp [state,mass]
  | succ n ih=>rw [state,sum_put,ih,mass_succ]
theorem fits_color [NeZero q] (R B:ℕ) (es:ℕ→Pair q) (n:ℕ) (room:B+B<(R-1)*q) (sparse:∀r,mass es n r≤B):
    fits R (state R es n) (es n) (color R es n):=pick R B _ _ room (fun r=>(total R es n r).le.trans (sparse r))

theorem capacity [NeZero q] (R B:ℕ) (es:ℕ→Pair q) (n:ℕ) (room:B+B<(R-1)*q) (sparse:∀r,mass es n r≤B):
    ∀r j,state R es n r j≤R:=by
  induction n with
  | zero=>intro r j;exact Nat.zero_le _
  | succ n ih=>
    have s (r:Fin q):mass es n r≤B:=((monotone_mass es r) (Nat.le_succ n)).trans (sparse r)
    exact bounded R _ _ _ (fits_color R B es n room s) (ih s)

#print axioms pick
#print axioms capacity
end Paper7.PermissionExposedFirstFit
