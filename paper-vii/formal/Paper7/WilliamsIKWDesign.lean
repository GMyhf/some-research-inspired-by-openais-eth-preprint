import Paper7.WilliamsIKWPacking
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! A uniformly specified Nisan--Wigderson design. The j-th coordinates of
the rows are graph values of polynomials whose coefficients are radix digits
of the row index. Two different rows meet in at most their degree. -/
noncomputable section
namespace Paper7.WilliamsIKW.Design
open scoped BigOperators
open Finset
def digits (s k:ℕ) (i:Fin (s^k)):Fin k→Fin s:=finFunctionFinEquiv.symm i
def polynomial (s k:ℕ) (i:Fin (s^k)):_root_.Polynomial (ZMod s):=
  ∑a:Fin k,Polynomial.C ((digits s k i a).val:ZMod s)*Polynomial.X^a.val
theorem coeff (s k:ℕ) [NeZero s] (i:Fin (s^k)) (j:Fin k):
    (polynomial s k i).coeff j.val=((digits s k i j).val:ZMod s):=by
  classical
  unfold polynomial;rw [Polynomial.finset_sum_coeff,Finset.sum_eq_single j]
  · simp
  · intro a _ ne;simp [Fin.val_ne_of_ne ne.symm]
  · simp
theorem inject (s k:ℕ) [NeZero s]:Function.Injective (polynomial s k):=by
  intro i j eq_;apply finFunctionFinEquiv.symm.injective;funext a;apply Fin.ext
  have same:=congrArg (fun p:_root_.Polynomial (ZMod s)=>p.coeff a.val) eq_
  simp only [coeff] at same
  have v:=congrArg ZMod.val same
  simpa only [ZMod.val_natCast_of_lt (digits s k i a).isLt,ZMod.val_natCast_of_lt (digits s k j a).isLt] using v
theorem degree (s k:ℕ) [Fact s.Prime] (i:Fin (s^k)):(polynomial s k i).natDegree≤k:=by
  unfold polynomial;apply Polynomial.natDegree_sum_le_of_forall_le;intro a _
  exact (Polynomial.natDegree_C_mul_X_pow_le ..).trans a.isLt.le
def row (s k:ℕ) (i:Fin (s^k)) (j:Fin m):ZMod s:=(polynomial s k i).eval (j.val:ZMod s)
theorem overlaps (s k:ℕ) [Fact s.Prime] (m:ℕ) (width:m≤s) (i j:Fin (s^k)) (ne:i≠j):
    (Finset.univ.filter (fun a:Fin m=>row s k i a=row s k j a)).card≤k:=by
  classical
  let S:=Finset.univ.filter (fun a:Fin m=>row s k i a=row s k j a)
  let emb:=fun a:Fin m=>(a.val:ZMod s)
  have one:Function.Injective emb:=by
    intro a b equal;apply Fin.ext;have v:=congrArg ZMod.val equal
    simpa only [emb,ZMod.val_natCast_of_lt (a.isLt.trans_le width),ZMod.val_natCast_of_lt (b.isLt.trans_le width)] using v
  have subset:S.image emb⊆Finset.univ.filter (fun z=>(polynomial s k i).eval z=(polynomial s k j).eval z):=by
    intro z hz;obtain ⟨x,hx,rfl⟩:=mem_image.mp hz;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  exact (Finset.card_image_of_injective S one).symm.le.trans ((Finset.card_le_card subset).trans
    (Recovery.agreement _ _ (fun e=>ne (inject s k e)) k (degree s k i) (degree s k j)))
end Paper7.WilliamsIKW.Design
#print axioms Paper7.WilliamsIKW.Design.overlaps
