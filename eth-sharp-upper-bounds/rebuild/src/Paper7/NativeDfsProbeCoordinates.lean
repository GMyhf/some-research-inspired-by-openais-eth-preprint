import Paper7.AlgebraPermissionModulusUnitDifference
import Paper7.AlgebraPermissionJetRingOne

/-! The actual finite sample used for Lagrange interpolation has a
constant V coefficient whose U coordinates are the bits of the index. -/
noncomputable section
namespace Paper7.NativeDfsProbe
open Polynomial MainReconstruction FinitePrecision NativeFinite PermissionModulusLift PermissionModulusPoints
  PermissionModulusUnitDifference PermissionJetRingRegisters PermissionCompanionPolynomial
open scoped Polynomial BigOperators
variable (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)

theorem point_coords (a:ℕ) (i:Fin (n+1)):(basis f hm degree).repr (point f (n+1) a) i=scalar (a.testBit i.val):=by
  classical
  let B:=basis f hm degree
  have form:point f (n+1) a=∑j:Fin (n+1),scalar (a.testBit j.val) • B j:=by
    unfold point poly;rw [map_sum];apply Finset.sum_congr rfl;intro j _
    rw [map_mul,map_pow,Algebra.smul_def,powers];rfl
  change B.repr (point f (n+1) a) i=_
  rw [form]
  simp only [map_sum,map_smul,Module.Basis.repr_self,Finsupp.finset_sum_apply,Finsupp.smul_apply,
    Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

def coordinate (w a r i:ℕ):Word w:=if r=0 ∧ a.testBit i=true then 1 else 0

theorem components {w ell:ℕ} (a:Fin (2^(n+1))) (r:Fin ell) (i:Fin (n+1)):
    array f hm degree (sample f (n+1) w ell a) r i=coordinate w a.val r.val i.val:=by
  rw [component];change coord (basis f hm degree) w (readJet ell r (takeJet ell (C (NativeWords.reduce _ w (point f (n+1) a.val))))) i=_
  rw [read_take,coeff_C]
  by_cases z:r.val=0
  · rw [if_pos z,coord_reduce];change TruncatedProbeMenu.reduce w ((basis f hm degree).repr (point f (n+1) a.val) i)=_
    rw [point_coords];cases at_:(a.val.testBit i.val) <;>simp [scalar,z,coordinate,at_]
  · rw [if_neg z,←map_zero (NativeWords.reduce (AdjoinRoot f) w),coord_reduce]
    simp [coordinate,z]
end Paper7.NativeDfsProbe
#print axioms Paper7.NativeDfsProbe.components
