import Paper7.AlgebraPermissionCoordinateResidue
import Paper7.AlgebraPermissionCompanionPolynomial

/-! For a genuine monic lift with irreducible reduction, the residue
cardinality and the full kernel of word-and-jet reduction are derived
from the public polynomial. Only actual invertibility is required. -/
namespace Paper7.PermissionCoordinateUnramified
open Polynomial AlgebraCapacity FinitePrecision PermissionCoordinateResidue
open scoped Polynomial

noncomputable abbrev red:TruncatedProbeMenu.Base→+*ZMod 2:=TruncatedProbeMenu.reduce 1
theorem red_surj:Function.Surjective red:=by
  intro x;refine ⟨(x.val:TruncatedProbeMenu.Base),?_⟩;rw [map_natCast,ZMod.natCast_zmod_val]
theorem red_kernel (x:TruncatedProbeMenu.Base) (h:red x=0):(2:TruncatedProbeMenu.Base)∣x:=by
  simpa only [pow_one] using (PromisePrecision.reduce_zero_iff 1 x).mp h

variable (f:TruncatedProbeMenu.Base[X])
abbrev Residue:=AdjoinRoot (f.map red)
noncomputable abbrev reduced:AdjoinRoot f→+*Residue f:=adjoinMap red f
theorem kernel (x:AdjoinRoot f) (h:reduced f x=0):(2:AdjoinRoot f)∣x:=by
  simpa only [map_ofNat] using adjoinMap_kernel (2:TruncatedProbeMenu.Base) red red_surj red_kernel f x h

variable (hm:f.Monic)
noncomputable def finite_:Fintype (Residue f):=Fintype.ofEquiv _ ((AdjoinRoot.powerBasis' (hm.map red)).basis.equivFun.toEquiv).symm


include hm in
theorem card: @Fintype.card (Residue f) (finite_ f hm)=2^f.natDegree:=by
  letI:Fintype (Residue f):=finite_ f hm
  rw [Fintype.card_congr ((AdjoinRoot.powerBasis' (hm.map red)).basis.equivFun.toEquiv),Fintype.card_fun,
    Fintype.card_fin,ZMod.card]
  change 2^(f.map red).natDegree=_
  rw [hm.natDegree_map red]

variable [Fact (Irreducible (f.map red))]
include hm in
theorem actual (n w ell:ℕ) (degree:f.natDegree=n+1) (hw:0<w) (hl:0<ell)
    (x:Jet (NativeWords.Word (AdjoinRoot f) w) ell) (regular:IsUnit x):
    x*PermissionCoordinateUnit.inverse x n w ell=1:=by
  letI:Fintype (Residue f):=finite_ f hm
  have two:reduced f 2=0:=by
    rw [map_ofNat]
    simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of (f.map red)) (show (2:ZMod 2)=0 by decide)
  exact PermissionCoordinateResidue.actual (reduced f) hw hl two (kernel f) n ((card f hm).trans (by rw [degree])) x regular

#print axioms kernel
#print axioms card
#print axioms actual
end Paper7.PermissionCoordinateUnramified
