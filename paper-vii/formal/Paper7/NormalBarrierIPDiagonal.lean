import InnerProductDiagonal
import Paper7.NormalBarrierSubsetOrder
import Paper7.AlgebraInnerRank
import Paper7.AlgebraUnramified
import Mathlib.LinearAlgebra.Matrix.Block

/-! Zeta change of coordinates is unitriangular in the common binary
subset order. After actual dyadic denominator clearance, the canonical
0/1 integer inner product has one indispensable scalar state per
nonempty subset of cardinality at most the output precision. -/

noncomputable section
namespace Paper7.NormalBarrier.IPPrecision
open scoped BigOperators Matrix
open Matrix Filtered NativeComplexity.PhaseDiagonal
open Crossing (order below)
variable {I:Type*} [Fintype I] [DecidableEq I]

abbrev Dim (I:Type*) [Fintype I] := Fin (2^Fintype.card I)
def subset (i:Dim I) := (order I).symm i

def zeta (I R:Type*) [Fintype I] [DecidableEq I] [CommRing R] : Matrix (Dim I) (Dim I) R :=
  of fun a b => if subset b⊆subset a then 1 else 0

theorem zeta_unit (R:Type*) [CommRing R] : IsUnit (zeta I R).det := by
  have lo : (zeta I R).BlockTriangular OrderDual.toDual := by
    intro i j lt
    change (if subset j⊆subset i then (1:R) else 0)=0
    exact if_neg (below (show i<j from lt))
  rw [det_of_lowerTriangular _ lo]
  simp [zeta]

def scalar (g:ℕ) (A B:Finset I) : ℤ := (2:ℤ)^g*(if Even (A∩B).card then 0 else 1)
def table (p g:ℕ) : Matrix (Dim I) (Dim I) (ZMod (2^(p+g))) := of fun a b => scalar g (subset a) (subset b)
def slot (p g:ℕ) (i:Dim I) : ZMod (2^(p+g)) := (2:ZMod (2^(p+g)))^g*((diagonalWeight (subset i):ℤ):ZMod (2^(p+g)))

theorem zeta_form (p g:ℕ) :
    table (I := I) p g=zeta I _ * diagonal (slot p g) * (zeta I _)ᵀ := by
  let R := ZMod (2^(p+g))
  ext a b
  have source := innerProduct_zeta_diagonal Finset.univ (subset a) (subset b) (Finset.subset_univ _)
  have asInt : scalar g (subset a) (subset b)=∑s:Finset I,
      (if s⊆subset a then (1:ℤ) else 0)*((2:ℤ)^g*diagonalWeight s)*(if s⊆subset b then 1 else 0) := by
    rw [scalar,source]
    simp only [Finset.powerset_univ,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _; ring
  have asRing := congrArg (fun z:ℤ => (z:R)) asInt
  push_cast at asRing
  rw [mul_apply]
  simp only [mul_diagonal,transpose_apply,zeta,of_apply,table]
  rw [←Equiv.sum_comp (order I) (fun i => (if subset i⊆subset a then (1:R) else 0)*slot p g i*(if subset i⊆subset b then 1 else 0))]
  simpa [subset,slot,R] using asRing

theorem two_power_zero (m t:ℕ) : (2:ZMod (2^m))^t=0 ↔ m≤t := by
  rw [show (2:ZMod (2^m))^t=((2^t:ℕ):ZMod (2^m)) by simp,ZMod.natCast_eq_zero_iff,
    Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)]

theorem slot_visible (p g:ℕ) (i:Dim I) :
    slot p g i≠0 ↔ (subset i).Nonempty ∧ (subset i).card≤p := by
  by_cases emp:subset i=∅
  · simp [slot,diagonalWeight,emp]
  · have sz : 0<(subset i).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr emp)
    let R := ZMod (2^(p+g))
    have eq : slot p g i=(-1:R)^((subset i).card-1)*(2:R)^(g+((subset i).card-1)) := by
      simp only [slot,diagonalWeight,emp,if_false,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,
        neg_eq_neg_one_mul (2:R),mul_pow,pow_add]; ring
    have unit : IsUnit ((-1:R)^((subset i).card-1)) := (isUnit_one.neg).pow _
    rw [eq,ne_eq,unit.mul_right_eq_zero, two_power_zero]
    have op := Finset.nonempty_iff_ne_empty.mpr emp
    constructor
    · intro h; exact ⟨op,by omega⟩
    · rintro ⟨_,le⟩; omega

theorem residue_units (p:ℕ) (hp:0<p) (x:ZMod (2^p)) :
    AlgebraCapacity.binaryReduction p hp x≠0 → IsUnit x := by
  intro nz
  have v : (x.val:ZMod 2)≠0 := by
    rw [←map_natCast (AlgebraCapacity.binaryReduction p hp),ZMod.natCast_zmod_val]; exact nz
  have cop := Nat.prime_two.coprime_iff_not_dvd.mpr (mt (ZMod.natCast_eq_zero_iff _ _).mpr v)
  rw [←ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime]
  exact cop.symm.pow_right _

def count (I:Type*) [Fintype I] (p:ℕ) := Nat.card {s:Finset I // s.Nonempty ∧ s.card≤p}

theorem least_states (p g:ℕ) (hp:0<p) :
    IsLeast {n | Factors (table (I := I) p g) n} (count I p) := by
  let R := ZMod (2^(p+g))
  letI : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective (Int.castRingHom R) ZMod.intCast_surjective
  let Z := zeta I R
  have u := zeta_unit (I := I) R
  have left : Z⁻¹*Z=1 := nonsing_inv_mul Z u
  have right : Zᵀ*Z⁻¹ᵀ=1 := by rw [←transpose_mul,left,transpose_one]
  let reduction := AlgebraCapacity.binaryReduction (p+g) (by omega)
  have least := diagonal_least reduction (residue_units (p+g) (by omega)) (slot (I := I) p g)
  have nc : Nat.card {i:Dim I // slot p g i≠0}=count I p := by
    let e := (order I).symm.subtypeEquiv (p := fun i => slot p g i≠0)
      (q := fun s:Finset I => s.Nonempty ∧ s.card≤p) (fun i => slot_visible p g i)
    exact Nat.card_congr e
  have equiv (n:ℕ) : Factors (table (I := I) p g) n ↔ Factors (diagonal (slot (I := I) p g)) n := by
    rw [zeta_form]; exact factors_split_iff Z Zᵀ Z⁻¹ Z⁻¹ᵀ left right _ 
  rw [←nc]
  exact ⟨(equiv _).mpr least.1,fun _ h => least.2 ((equiv _).mp h)⟩

end Paper7.NormalBarrier.IPPrecision

#print axioms Paper7.NormalBarrier.IPPrecision.least_states
