import Paper7.AlgebraPermissionSparseRadix
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div

/-! An attained integer or DVR polynomial can be shortened before choosing
any interpolation nodes. The monic product over one complete residue
alphabet has positive uniformizer content everywhere. -/
namespace Paper7.SparseDegree
open Finset Polynomial SparseRadix
variable {R D:Type} [CommRing R] [IsDomain R] [Fintype D] {π:R} (sys:Digits π D)

noncomputable def block:R[X]:=∏d:D,(X-C (sys.repr d))
omit [IsDomain R] in
theorem monic: (block sys).Monic:=monic_prod_of_monic _ _ (fun _ _=>monic_X_sub_C _)

theorem degree:(block sys).natDegree=Fintype.card D:=by
  classical
  rw [block,natDegree_prod]
  · simp
  · intro i _;exact X_sub_C_ne_zero _

omit [IsDomain R] in
theorem block_content (x:R):π∣(block sys).eval x:=by
  obtain ⟨d,h⟩:=sys.cover x
  unfold block;rw [eval_prod]
  exact (by simpa using h:π∣(X-C (sys.repr d)).eval x).trans (dvd_prod_of_mem _ (mem_univ d))

noncomputable def truncate (p:ℕ) (P:R[X]):R[X]:=P%ₘ((block sys)^p)

theorem low [Nonempty D] (p:ℕ) (hp:0<p) (P:R[X]):(truncate sys p P).natDegree<Fintype.card D*p:=by
  have deg_:((block sys)^p).natDegree=Fintype.card D*p:=by rw [natDegree_pow,degree,mul_comm]
  have big:(block sys)^p≠1:=by
    intro e
    have pos:0<Fintype.card D*p:=Nat.mul_pos Fintype.card_pos hp
    rw [e,natDegree_one] at deg_;omega
  exact (natDegree_modByMonic_lt P ((monic sys).pow p) big).trans_eq deg_

omit [IsDomain R] in
theorem congruent (p:ℕ) (P:R[X]) (x:R):π^p∣P.eval x-(truncate sys p P).eval x:=by
  have split:=congrArg (Polynomial.eval x) (modByMonic_add_div P ((monic sys).pow p))
  simp only [eval_add,eval_mul,eval_pow] at split
  change π^p∣P.eval x-(P%ₘ((block sys)^p)).eval x
  rw [←split,add_sub_cancel_left]
  exact (pow_dvd_pow_of_dvd (block_content sys x) p).mul_right _

#print axioms low
#print axioms congruent
end Paper7.SparseDegree
