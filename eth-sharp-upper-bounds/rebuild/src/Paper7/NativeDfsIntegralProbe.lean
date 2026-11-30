import Paper7.AlgebraPermissionModulusUnitDifference
import Paper7.FinitePrecisionPromisePID
import Paper7.FinitePrecisionNativeProbes
import Paper7.AlgebraFrozenOrder
import Mathlib.RingTheory.Ideal.GoingUp

/-! The real binary power-basis probes are separated in the
untruncated integral coefficient order. We first identify the
maximal ideal of the original odd-denominator localization and
then pass to its finite monic algebra. -/
noncomputable section
namespace Paper7.NativeDfsProbe.Integral
open TruncatedProbeMenu PermissionCoordinateUnramified PermissionModulusPoints AlgebraCapacity Polynomial
open scoped Polynomial

theorem base_unit (x:Base) (nz:red x≠0):IsUnit x:=by
  have x0:x≠0:=fun z=>nz (z ▸ map_zero red)
  obtain ⟨b,u,hu⟩:=PromisePrecision.base_power_associated x x0
  cases b with
  | zero=>rw [pow_zero,one_mul] at hu;exact hu ▸ u.isUnit
  | succ b=>
    exfalso;apply nz;rw [←hu,map_mul,map_pow,map_ofNat,show (2:ZMod 2)=0 by decide,zero_pow (Nat.succ_ne_zero _),zero_mul]

theorem max_two {J:Ideal Base} (h:J.IsMaximal):(2:Base)∈J:=by
  have inside:J≤RingHom.ker red:=by
    intro x mem;change red x=0
    by_contra outside
    exact h.ne_top (J.eq_top_of_isUnit_mem mem (base_unit x outside))
  have eq:=h.eq_of_le (RingHom.ker_ne_top red) inside
  rw [eq];change red 2=0;rw [map_ofNat];decide

variable (f:Base[X]) (hm:f.Monic)

include hm in
theorem upstairs_two {J:Ideal (AdjoinRoot f)} (h:J.IsMaximal):(2:AdjoinRoot f)∈J:=by
  letI:Module.Finite Base (AdjoinRoot f):=hm.finite_adjoinRoot
  letI:J.IsMaximal:=h
  have base:=max_two (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R:=Base) J)
  change algebraMap Base (AdjoinRoot f) 2∈J at base
  rwa [map_ofNat] at base

variable [Fact (Irreducible (f.map red))]
include hm in
theorem unit_of_residue (x:AdjoinRoot f) (nz:reduced f x≠0):IsUnit x:=by
  obtain ⟨y,inv⟩:=adjoinMap_surjective red red_surj f ((reduced f x)⁻¹)
  have one_:reduced f (1-x*y)=0:=by
    rw [map_sub,map_one,map_mul,show reduced f y=(reduced f x)⁻¹ from inv,mul_inv_cancel₀ nz,sub_self]
  by_contra bad
  obtain ⟨J,maxJ,mem⟩:=exists_max_ideal_of_mem_nonunits bad
  have rest:=J.mem_of_dvd (kernel f _ one_) (upstairs_two f hm maxJ)
  have both:=J.add_mem rest (J.mul_mem_right y mem)
  rw [sub_add_cancel] at both
  exact maxJ.ne_top (J.eq_top_of_isUnit_mem both isUnit_one)

def liftPoint (ell e i:ℕ):NativeOrder.Coeff f ell:=AdjoinRoot.of _ (point f e i)

include hm in
theorem regular {e N:ℕ} (deg:f.natDegree=e) (cap:N≤2^e) (ell:ℕ):
    NativeProbes.Separated (fun i:Fin N=>liftPoint f ell e i.val):=by
  intro i j neq
  let a:Fin (2^e):=⟨i.val,i.isLt.trans_le cap⟩
  let b:Fin (2^e):=⟨j.val,j.isLt.trans_le cap⟩
  have nz:reduced f (point f e a.val-point f e b.val)≠0:=by
    rw [map_sub,sub_ne_zero]
    exact fun eq=>neq (Fin.ext (congrArg (fun k:Fin (2^e)=>k.val) (injective f hm e deg (show residuePoint f e a=residuePoint f e b from eq))))
  simpa only [liftPoint,map_sub] using (unit_of_residue f hm _ nz).map (AdjoinRoot.of ((X:(AdjoinRoot f)[X])^ell))
end Paper7.NativeDfsProbe.Integral
#print axioms Paper7.NativeDfsProbe.Integral.regular
