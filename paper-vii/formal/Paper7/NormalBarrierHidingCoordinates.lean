import Paper7.AlgebraNativeWordCoordinates
import Paper7.NativeBinaryMask
import Paper7.NormalBarrierAdaptive

/-! Divisibility in the actual odd order annihilates every integral
basis coordinate at the corresponding continuous low-digit window.
An adaptive controller, including its public weight choices, receives
the same all-zero replies throughout the resulting transcript. -/
noncomputable section
namespace Paper7.NormalBarrier.HidingCoordinates
open TruncatedProbeMenu (Base reduce)
open scoped BigOperators
variable {R J : Type} [CommRing R] [Algebra Base R] [Fintype J]

omit [Fintype J] in
theorem coordinate_dvd (B : Module.Basis J Base R) {x : R} {k : ℕ}
    (divisible : (2:R)^k∣x) (j : J) : (2:Base)^k∣B.repr x j := by
  obtain ⟨y,rfl⟩:=divisible
  have scale : (2:R)^k*y=(2:Base)^k • y := by simp only [Algebra.smul_def,map_pow,map_ofNat]
  refine ⟨B.repr y j,?_⟩
  rw [scale,map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem low_coordinate (B : Module.Basis J Base R) {x : R} {k p : ℕ}
    (divisible : (2:R)^k∣x) (low : p≤k) (j : J) :
    NativeFinite.coord B p (NativeWords.reduce R p x) j=0 := by
  rw [NativeFinite.coord_reduce,PromisePrecision.reduce_zero_iff]
  exact (pow_dvd_pow (2:Base) low).trans (coordinate_dvd B divisible j)

def bit (B : Module.Basis J Base R) (p : ℕ) (x : R) (j : J) (i : ℕ) : Bool :=
  (NativeFinite.coord B p (NativeWords.reduce R p x) j).val.testBit i

theorem bit_zero (B : Module.Basis J Base R) {x : R} {k p : ℕ}
    (divisible : (2:R)^k∣x) (low : p≤k) (j : J) (i : ℕ) : bit B p x j i=false := by
  rw [bit,low_coordinate B divisible low,ZMod.val_zero,Nat.zero_testBit]

theorem all_bits (B : Module.Basis J Base R) {x : R} {k p : ℕ}
    (divisible : (2:R)^k∣x) (low : p≤k) (j : J) :
    BitStream.low p (NativeFinite.coord B p (NativeWords.reduce R p x) j).val []=List.replicate p false := by
  rw [low_coordinate B divisible low,ZMod.val_zero]
  exact NativeBinary.low_zero p

theorem adaptive_zero {I Q : Type} (read : Q→I→Bool) (zero : ∀q x,read q x=false)
    (program : Adaptive.Algorithm Q Bool) (x y : I) :
    Adaptive.evaluate read x program=Adaptive.evaluate read y program :=
  Adaptive.same read program x y (fun q _=>(zero q x).trans (zero q y).symm)

theorem adaptive_path {I Q : Type} (read : Q→I→Bool) (zero : ∀q x,read q x=false)
    (program : Adaptive.Algorithm Q Bool) (x y : I) :
    Adaptive.path read x program=Adaptive.path read y program := by
  induction program with
  | halt=>rfl
  | ask q next ih=>simp only [Adaptive.path,zero];exact congrArg (List.cons q) (ih false)

end Paper7.NormalBarrier.HidingCoordinates
#print axioms Paper7.NormalBarrier.HidingCoordinates.low_coordinate
#print axioms Paper7.NormalBarrier.HidingCoordinates.adaptive_path
