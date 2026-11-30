import Paper7.FourCloneMomentRowMark
import Paper7.FourCloneMomentKnownColumns

/-! The unchanged target child has an explicit nonnegative integer
mass on each actual column assignment. The differentiated target row
has negative integer sum and absolute value at most twice this mass. -/
noncomputable section
namespace Paper7.FourCloneMoment.MarkedRows
open FinitePrecision NativeNetwork NativePackets NativeTiles SelectedRows ModeLabels
  PermissionUniversalVertex PermissionUniversalSoft
open scoped BigOperators Classical
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool) {a B d r:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F d r)
  (s:Symbols B r) (live:0<a) (pr:Printed O.tiles s) (g:Fin r)
def natural (x:ColBits O.tiles g):ℕ:=∏v,CNF.natWeight G reg σ F O g v ((OldColumns.coords F O g).symm x v)
theorem sum_nat:(∑x:ColBits O.tiles g,natural G reg σ F O g x)=CNF.baseNat G reg σ F O g:=by
  rw [←(OldColumns.coords F O g).sum_comp,CNF.baseNat,←Columns.baseline]
  exact Finset.sum_congr rfl (fun x _=>by simp [natural])
theorem ordinary (sep:Routing.separate F) (x:ColBits O.tiles g):
    retainedCol F O g x*Mode.rowProduct F O g x=(natural G reg σ F O g x:ℚ):=by
  obtain ⟨j,rfl⟩:=(OldColumns.coords F O g).surjective x
  rw [CNF.weighted G reg σ F O sep];simp only [natural,Equiv.symm_apply_apply,Nat.cast_prod,CNF.literal_weight]
def differentiated (k:Fin B) (i:Fin (O.tiles.rows k g)):ℚ:=
  ∑x:ColBits O.tiles g,retainedCol F O g x*
    ∑y:RowBits O.tiles g,retainedRow F O g y*rowTerm G reg σ F O s g k i y x
def digitMoment (e:CNF.Wire G):ℕ:=
  ∑x:ColBits O.tiles g,natural G reg σ F O g x*(read G reg σ F O g x e).toNat
def W (x:ColBits O.tiles g):ℚ:=natural G reg σ F O g x
theorem positive:(0:ℚ)<∑x:ColBits O.tiles g,W G reg σ F O g x:=by
  unfold W;rw [←Nat.cast_sum,sum_nat];exact_mod_cast CNF.base_positive G reg σ F O g
include live pr in
theorem by_bits (sep:Routing.separate F) (k:Fin B) (i:Fin (O.tiles.rows k g)):
    let e:=wire G reg σ F O g k i
    differentiated G reg σ F O s g k i=∑x:ColBits O.tiles g,W G reg σ F O g x*
      DerivativeVertex.correction (c a) (read G reg σ F O g x e) (read G reg σ F O g x (e.1,!e.2)):=by
  apply Finset.sum_congr rfl;intro x _
  rw [transformed G reg σ F O s live pr g sep k i x,←mul_assoc,ordinary G reg σ F O g sep x];rfl
theorem sum_digit (e:CNF.Wire G):
    (∑x:ColBits O.tiles g,W G reg σ F O g x*DerivativeVertex.digit (read G reg σ F O g x e))=(digitMoment G reg σ F O g e:ℚ):=by
  unfold digitMoment;rw [Nat.cast_sum]
  apply Finset.sum_congr rfl;intro x _;cases b:read G reg σ F O g x e <;>simp [DerivativeVertex.digit,W]
include live pr in
theorem evaluated (sep:Routing.separate F) (k:Fin B) (i:Fin (O.tiles.rows k g)):
    let e:=wire G reg σ F O g k i
    differentiated G reg σ F O s g k i= -(CNF.baseNat G reg σ F O g:ℚ)+DerivativeVertex.fraction (c a)*
      ((digitMoment G reg σ F O g e:ℚ)-digitMoment G reg σ F O g (e.1,!e.2)):=by
  rw [by_bits G reg σ F O s live pr g sep,DerivativeVertex.bounded_sum,sum_digit,sum_digit]
  apply congrArg (·+_);apply congrArg Neg.neg;unfold W;rw [←Nat.cast_sum,sum_nat]
include live pr in
theorem signed (sep:Routing.separate F) (k:Fin B) (i:Fin (O.tiles.rows k g)):
    -(2*(CNF.baseNat G reg σ F O g:ℚ))≤differentiated G reg σ F O s g k i ∧
      differentiated G reg σ F O s g k i<0:=by
  have neg:c a<0:=by dsimp only [c];exact_mod_cast Kernel.binomial_sign a
  have bounds (e:CNF.Wire G):digitMoment G reg σ F O g e≤CNF.baseNat G reg σ F O g:=by
    rw [←sum_nat];apply Finset.sum_le_sum;intro x _;cases b:read G reg σ F O g x e <;>simp
  let e:=wire G reg σ F O g k i
  have lin:=DerivativeVertex.fraction_bounds (c a) neg
  have l:(-(CNF.baseNat G reg σ F O g:ℚ))≤(digitMoment G reg σ F O g e:ℚ)-digitMoment G reg σ F O g (e.1,!e.2):=by
    have j:((digitMoment G reg σ F O g (e.1,!e.2):ℕ):ℚ)≤CNF.baseNat G reg σ F O g:=by exact_mod_cast bounds (e.1,!e.2)
    linarith [Nat.cast_nonneg (α:=ℚ) (digitMoment G reg σ F O g e)]
  constructor
  · rw [evaluated G reg σ F O s live pr g sep]
    have m:=mul_le_mul_of_nonneg_left l lin.1.le
    have h:=mul_le_mul_of_nonneg_right lin.2.le (Nat.cast_nonneg (α:=ℚ) (CNF.baseNat G reg σ F O g))
    linarith
  · rw [by_bits G reg σ F O s live pr g sep]
    exact DerivativeVertex.sum_negative _ (fun _=>Nat.cast_nonneg _) (positive G reg σ F O g) _ _ (c a) neg
end Paper7.FourCloneMoment.MarkedRows
#print axioms Paper7.FourCloneMoment.MarkedRows.evaluated
#print axioms Paper7.FourCloneMoment.MarkedRows.signed
