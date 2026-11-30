import Paper7.AlgebraNativeCommonOrder
import Paper7.AlgebraPermissionModulusPoints
import Mathlib.RingTheory.Ideal.GoingUp

/-! The genuine scalar ring and interpolation points selected by the
original binary-modulus printer. Irreducible reduction implies that the
scalar order is local, not merely that its finite quotients are local.
Thus the original binary point lifts have exact unit differences. -/
noncomputable section
namespace Paper7.NativeScalar
open TruncatedProbeMenu NativeCauchy Polynomial AlgebraCapacity
open PermissionCoordinateUnramified
open scoped Polynomial

theorem base_unit_of_residue {x : Base} (hx : red x≠0) : IsUnit x := by
  have nonzero : x≠0 := by
    intro h
    apply hx
    rw [h,map_zero]
  obtain ⟨n,u,hu⟩:=PromisePrecision.base_power_associated x nonzero
  cases n with
  | zero =>
      simp only [pow_zero,one_mul] at hu
      exact hu ▸ u.isUnit
  | succ n =>
      apply False.elim
      apply hx
      rw [←hu,map_mul,map_pow,map_ofNat,show (2:ZMod 2)=0 from by decide,
        zero_pow (Nat.succ_ne_zero n),zero_mul]

theorem base_maximal (I : Ideal Base) (hI : I.IsMaximal) : I=RingHom.ker red := by
  apply hI.eq_of_le (RingHom.ker_ne_top red)
  intro x hx
  change red x=0
  by_contra nz
  exact hI.ne_top (I.eq_top_of_isUnit_mem hx (base_unit_of_residue nz))

theorem residue_surjective (s : Spec) : Function.Surjective (residue s) :=
  adjoinMap_surjective red red_surj s.f

theorem residue_kernel (s : Spec) (x : Integral s) (hx : residue s x=0) :
    (2:Integral s)∣x := PermissionCoordinateUnramified.kernel s.f x hx

theorem residue_kernel_maximal (s : Spec) : (RingHom.ker (residue s)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (residue s) (residue_surjective s)

theorem scalar_maximal (s : Spec) (I : Ideal (Integral s)) (hI : I.IsMaximal) :
    I=RingHom.ker (residue s) := by
  letI : I.IsMaximal:=hI
  have baseMax : (I.comap (algebraMap Base (Integral s))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal I
  have twoBase : (2:Base)∈I.comap (algebraMap Base (Integral s)) := by
    rw [base_maximal _ baseMax]
    change red 2=0
    rw [map_ofNat]
    decide
  have two : (2:Integral s)∈I := by
    change algebraMap Base (Integral s) (2:Base)∈I at twoBase
    simpa only [map_ofNat] using twoBase
  have contained : RingHom.ker (residue s)≤I := by
    intro x hx
    obtain ⟨y,rfl⟩:=residue_kernel s x hx
    exact I.mul_mem_right y two
  exact ((residue_kernel_maximal s).eq_of_le hI.ne_top contained).symm

instance integralLocal (s : Spec) : IsLocalRing (Integral s) :=
  IsLocalRing.of_unique_max_ideal
    ⟨RingHom.ker (residue s),residue_kernel_maximal s,fun I hI=>scalar_maximal s I hI⟩

theorem unit_of_residue (s : Spec) {x : Integral s} (hx : residue s x≠0) : IsUnit x := by
  by_contra nonunit
  obtain ⟨I,hI,inside⟩:=exists_max_ideal_of_mem_nonunits nonunit
  rw [scalar_maximal s I hI] at inside
  exact hx inside

theorem unit_iff_residue (s : Spec) (x : Integral s) : IsUnit x ↔ residue s x≠0 :=
  ⟨fun h=>(h.map (residue s)).ne_zero,unit_of_residue s⟩

def originalSpec (size : ℕ) : Spec where
  f:=PermissionModulusLift.lifted size
  monic:=PermissionModulusLift.monic size
  reduced:=PermissionModulusLift.irreducible size

theorem original_degree (size : ℕ) :
    (originalSpec size).f.natDegree=PermissionModulusSchedule.degree size :=
  PermissionModulusLift.natDegree size

theorem point_capacity (size n : ℕ) (bound : n≤(max 2 size)^4) :
    n≤2^(PermissionModulusSchedule.degree size) := by
  apply bound.trans
  have h:=Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) (max 2 size)) 4
  simpa only [PermissionModulusSchedule.degree,PermissionModulusSchedule.log_,
    PermissionModulusSchedule.edges,←pow_mul,Nat.mul_comm] using h

def originalPoint (size n : ℕ) (i : Fin n) : Integral (originalSpec size) :=
  PermissionModulusPoints.point (PermissionModulusLift.lifted size)
    (PermissionModulusSchedule.degree size) i.val

theorem original_separated (size n : ℕ)
    (room : n≤2^(PermissionModulusSchedule.degree size)) :
    NativeProbes.Separated (originalPoint size n) := by
  intro i j different
  apply unit_of_residue (originalSpec size)
  rw [map_sub,sub_ne_zero]
  intro equal
  let e:=PermissionModulusSchedule.degree size
  let ii : Fin (2^e):=⟨i.val,i.isLt.trans_le room⟩
  let jj : Fin (2^e):=⟨j.val,j.isLt.trans_le room⟩
  have identity : PermissionModulusPoints.residuePoint (PermissionModulusLift.lifted size) e ii=
      PermissionModulusPoints.residuePoint (PermissionModulusLift.lifted size) e jj := equal
  have same : ii=jj := PermissionModulusPoints.injective _
    (PermissionModulusLift.monic size) e (PermissionModulusLift.natDegree size) identity
  exact different (Fin.ext (congrArg (fun u : Fin (2^e)=>u.val) same))

end Paper7.NativeScalar
#print axioms Paper7.NativeScalar.base_unit_of_residue
#print axioms Paper7.NativeScalar.scalar_maximal
#print axioms Paper7.NativeScalar.integralLocal
#print axioms Paper7.NativeScalar.unit_iff_residue
#print axioms Paper7.NativeScalar.original_degree
#print axioms Paper7.NativeScalar.point_capacity
#print axioms Paper7.NativeScalar.original_separated
