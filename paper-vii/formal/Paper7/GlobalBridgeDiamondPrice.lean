import Paper7.GlobalBridgeDiamondMatrix
import Paper7.GlobalBridgeCertificates
/-! A determinant is a genuine separating polynomial for the rank-h
factorization format. Every other integer separator pays the same r
bits on the original 0/1 target by comparison with the integral
rank-h completion. -/
noncomputable section
namespace Paper7.GlobalBridge.Diamonds
open Matrix MvPolynomial Integral
open scoped Classical BigOperators

abbrev Big (r:ℕ):=V r⊕Unit
def point {I R:Type} (M:Matrix I I R):I×I→R:=fun ij=>M ij.1 ij.2
def Det (r:ℕ):MvPolynomial (Big r×Big r) ℤ:=Matrix.det (fun i j:Big r=>(X (i,j):MvPolynomial (Big r×Big r) ℤ))
theorem det_eval {R:Type} [CommRing R] (r:ℕ) (M:Matrix (Big r) (Big r) R):
    at_ (point M) (Det r)=M.det:=by
  let e:=eval₂Hom (Int.castRingHom R) (point M)
  let u:Matrix (Big r) (Big r) (MvPolynomial (Big r×Big r) ℤ):=fun i j=>X (i,j)
  change e u.det=_
  rw [e.map_det];congr 1;ext i j;change eval₂ _ (point M) (X (i,j))=_;rw [eval₂_X];rfl

def price (r:ℕ) (E:MvPolynomial (Big r×Big r) ℤ):ℕ:=padicValInt 2 (at_ (point (target r)) E)
def separator (r:ℕ) (E:MvPolynomial (Big r×Big r) ℤ):Prop:=
  at_ (point (target r)) E≠0 ∧ ∀(L:Matrix (Big r) (V r) ℂ) (R:Matrix (V r) (Big r) ℂ),at_ (point (L*R)) E=0

theorem det_sep (r:ℕ):separator r (Det r):=by
  refine ⟨by rw [det_eval,det_target];exact neg_ne_zero.mpr (pow_ne_zero _ (by decide)),fun L R=>?_⟩
  rw [det_eval];by_contra nz
  have full:=Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
  have less: (L*R).rank≤Fintype.card (V r):=(Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  rw [full] at less;simp only [Big,Fintype.card_sum,Fintype.card_unit] at less;omega

theorem det_price (r:ℕ):price r (Det r)=r:=by
  rw [price,det_eval,det_target]
  change padicValNat 2 ((-(2:ℤ)^r).natAbs)=r
  simp only [Int.natAbs_neg,Int.natAbs_pow];exact padicValNat.prime_pow _

def castMatrix {I J R:Type} [CommRing R] (M:Matrix I J ℤ):Matrix I J R:=fun i j=>(M i j:R)
theorem cast_product {I J K R:Type} [CommRing R] [Fintype J] (L:Matrix I J ℤ) (B:Matrix J K ℤ):
    castMatrix (R:=R) (L*B)=castMatrix L*castMatrix B:=by ext i j;simp [castMatrix,Matrix.mul_apply]

theorem divisor (r:ℕ) (E:MvPolynomial (Big r×Big r) ℤ) (s:separator r E):
    (2:ℤ)^r∣at_ (point (target r)) E:=by
  let L:=stack (U r) (unitRow (start r));let R:=join (1:Matrix (V r) (V r) ℤ) (col r)
  have fact:L*R=completion r:=factor r
  have z:at_ (point (completion r)) E=0:=by
    apply (Int.cast_injective (α:=ℂ))
    change (Int.castRingHom ℂ) (at_ (point (completion r)) E)=_
    rw [natural,←fact,Int.cast_zero]
    change at_ (point (castMatrix (R:=ℂ) (L*R))) E=(0:ℂ)
    rw [cast_product];apply s.2
  let f:=Int.castRingHom (ZMod (2^r))
  have same:f∘point (target r)=f∘point (completion r):=funext (fun ij=>close r ij.1 ij.2)
  have e:=natural f (point (target r)) E
  rw [same,←natural,z,map_zero] at e
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e

theorem all_price (r:ℕ) (E:MvPolynomial (Big r×Big r) ℤ) (s:separator r E):r≤price r E:=by
  apply (padicValNat_dvd_iff_le (p:=2) (Int.natAbs_ne_zero.mpr s.1)).mp
  simpa using Int.natAbs_dvd_natAbs.mpr (divisor r E s)

def attained (r k:ℕ):Prop:=∃E,separator r E ∧ price r E=k
theorem feasible (r:ℕ):∃k,attained r k:=⟨r,Det r,det_sep r,det_price r⟩
def delta (r:ℕ):ℕ:=Nat.find (feasible r)
theorem exact_ (r:ℕ):delta r=r:=by
  apply le_antisymm (Nat.find_min' (feasible r) ⟨Det r,det_sep r,det_price r⟩)
  obtain ⟨E,s,e⟩:=Nat.find_spec (feasible r)
  change r≤Nat.find _;rw [←e];exact all_price r E s
end Paper7.GlobalBridge.Diamonds
#print axioms Paper7.GlobalBridge.Diamonds.divisor
#print axioms Paper7.GlobalBridge.Diamonds.exact_
