import Paper7.AlgebraPermissionModulusPoints
import Paper7.AlgebraPermissionJetInverseMachine

/-! The public interpolation-node differences are units by direct
reduction of their actual indices; no supplied unit witness, inverse
word, or interpolation table is needed. -/
namespace Paper7.PermissionModulusUnitDifference
open Polynomial PermissionCoordinateResidue PermissionCoordinateUnramified PermissionModulusPoints
  PermissionCoordinateUnit AlgebraCapacity FinitePrecision NativeWords PermissionJetRingRegisters
open scoped Polynomial
variable (f:TruncatedProbeMenu.Base[X])
theorem two:reduced f 2=0:=by
  rw [map_ofNat]
  simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of (f.map red)) (show (2:ZMod 2)=0 by decide)
noncomputable def sample (e w ell:ℕ) (a:Fin (2^e)):AlgebraWord f w ell:=
  AdjoinRoot.of _ (NativeWords.reduce (AdjoinRoot f) w (point f e a.val))

variable [Fact (Irreducible (f.map red))]
theorem residue {e w ell:ℕ} (hw:0<w) (hl:0<ell) (a:Fin (2^e)):
    jetMap (reduced f) hw hl (two f) (sample f e w ell a)=residuePoint f e a:=by
  change wordMap (reduced f) w hw (two f) (jetConstant hl (AdjoinRoot.of _ _))=_
  rw [jetConstant,AdjoinRoot.lift_of];rfl

theorem regular (hm:f.Monic) (n:ℕ) (degree:f.natDegree=n+1) {w ell:ℕ} (hw:0<w) (hl:0<ell)
    (i j:Fin (2^(n+1))) (different:i≠j):
    let x:=sample f (n+1) w ell i-sample f (n+1) w ell j
    x*inverse x n w ell=1 ∧ IsUnit x:=by
  letI:Fintype (Residue f):=finite_ f hm
  let e:=n+1;let x:=sample f e w ell i-sample f e w ell j
  let φ:=jetMap (reduced f) hw hl (two f)
  have nz:φ x≠0:=by
    change jetMap (reduced f) hw hl (two f) (_-_ )≠0
    rw [map_sub,residue,residue,sub_ne_zero]
    exact fun eq=>different (injective f hm e degree eq)
  have pwr:((2:AlgebraWord f w ell)^w)=0:=by
    have eq:=congrArg (AdjoinRoot.of ((Polynomial.X:(NativeWords.Word (AdjoinRoot f) w)[X])^ell)) (NativeWords.two_zero (AdjoinRoot f) w)
    simpa only [map_pow,map_ofNat,map_zero] using eq
  have ok:=PermissionCoordinateUnit.unit φ (jetV (NativeWords.Word (AdjoinRoot f) w) ell) n w ell ((card f hm).trans (by rw [degree]))
    pwr (jetV_pow ..) (jet_kernel (reduced f) hw hl (two f) (kernel f)) x nz
  exact ⟨ok,isUnit_of_mul_eq_one _ _ ok⟩

theorem original (s w ell:ℕ) (hw:0<w) (hl:0<ell)
    (i j:Fin (2^(PermissionModulusSchedule.degree s))) (different:i≠j):
    let e:=PermissionModulusSchedule.degree s;let f:=PermissionModulusLift.lifted s
    let x:=sample f e w ell i-sample f e w ell j
    x*inverse x (e-1) w ell=1 ∧ IsUnit x:=by
  let e:=PermissionModulusSchedule.degree s;let f:=PermissionModulusLift.lifted s
  letI:Fact (Irreducible (f.map red)):=⟨PermissionModulusLift.irreducible s⟩
  have byDegree (m:ℕ) (deg:f.natDegree=m) (pos:0<m) (a b:Fin (2^m)) (ne:a≠b):
      let y:=sample f m w ell a-sample f m w ell b
      y*inverse y (m-1) w ell=1 ∧ IsUnit y:=by
    cases m with
    | zero=>omega
    | succ n=>exact regular f (PermissionModulusLift.monic s) n deg hw hl a b ne
  exact byDegree e (PermissionModulusLift.natDegree s) (PermissionModulusSchedule.capacity s).2.2.1 i j different
#print axioms regular
#print axioms original
end Paper7.PermissionModulusUnitDifference
