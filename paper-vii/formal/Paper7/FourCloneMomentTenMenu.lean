import Paper7.FourCloneMomentWholeDegree
import Paper7.FourCloneMomentOriginalChild
import Paper7.NativeDfsLagrangeOriginal

/-! Choose exactly 10M+1 printed binary-coordinate lifts at the
one designated outer node. They are available at the original
precision, distinct modulo the maximal ideal, and sufficient for
the first coefficient of each evaluated completed polynomial. -/
noncomputable section
namespace Paper7.FourCloneMoment.TenMenu
open CNF Label OriginalFile PaperRing FinitePrecision NativeNetwork NativePackets ModeLabels SelectedRows
open NativeDfsLagrange.Original PermissionSchedule NativeProbes PermissionModulusSchedule Polynomial
open scoped Polynomial BigOperators
set_option maxHeartbeats 550000
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
def budget:=10*M G
def points:=budget G+1
def bins (s p j:ℕ):WordAt s p:=NativeDfsProbe.node (PermissionModulusLift.lifted s) (PermissionModulusSchedule.degree s) p 1 j
theorem nil (s p:ℕ):(2:WordAt s p)^p=0:=by
  let f:=PermissionModulusLift.lifted s
  let cast_:=AdjoinRoot.of ((X:(NativeWords.Word (AdjoinRoot f) p)[X])^1)
  simpa only [map_pow,map_ofNat,map_zero] using congrArg cast_ (NativeWords.two_zero (AdjoinRoot f) p)
include regular in
theorem available (large:4≤appendixDepth (inputSize G)):
    0<budget G ∧ budget G≤precision G ∧ points G≤M G*(2*L G-1)+1 ∧ points G≤2^(PermissionModulusSchedule.degree (inputSize G)):=by
  let s:=inputSize G;let m:=M G;let u:=appendixDepth s;let l:=L G
  have sizes:=original_numbers G regular
  have dim:2*s=21*Fintype.card V ∧ m=24*Fintype.card V:=⟨sizes.1,sizes.2.1⟩
  have thick:=schedule G regular large;dsimp only at thick;rw [←depth G large] at thick
  have lo:64≤l:=thick.2.2.1
  have enough:l≤m:=(numbers_fee G regular large).1
  have uc:u≤l:=by
    change u≤2^(k G+1);rw [depth G large];exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (show u≤2*u by omega))
  have up:24*m*l≤precision G*u:=thick.2.2.2.2.1
  have uPos:0<u:=by dsimp only [u,s];omega
  have mPos:0<m:=by omega
  have w:10*m≤precision G:=by
    apply Nat.le_of_mul_le_mul_right (c:=u) _ uPos
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide:10≤24)) uc).trans up
  have menu:10*m+1≤m*(2*l-1)+1:=by
    have lim:=Nat.mul_le_mul_left m (show 10≤2*l-1 by omega);omega
  have tiny:6≤s:=by omega
  have e:s≤edges s:=Nat.le_max_right _ _
  have top:s≤2^(log_ s):=e.trans (Nat.le_pow_clog (by decide) _)
  have grid:s^4≤2^(PermissionModulusSchedule.degree s):=by unfold PermissionModulusSchedule.degree;rw [Nat.mul_comm,pow_mul];exact Nat.pow_le_pow_left top 4
  have lin:m≤3*s:=by omega
  have floor:s^2≥36:=by nlinarith
  have pos:s≤s^2:=by nlinarith
  have sqsmall:10*m+1≤s^4:=by
    have h:=Nat.mul_le_mul floor pos
    nlinarith only [h,lin,tiny]
  exact ⟨Nat.mul_pos (by decide) mPos,w,menu,sqsmall.trans grid⟩
omit [DecidableEq V] in
theorem separated (bpos:0<budget G) (cap:points G≤2^(PermissionModulusSchedule.degree (inputSize G))):
    Separated (fun j:Fin (points G)=>bins (inputSize G) (budget G) j.val):=by
  let s:=inputSize G;let f:=PermissionModulusLift.lifted s
  letI:Fact (Irreducible (f.map PermissionCoordinateUnramified.red)):=⟨PermissionModulusLift.irreducible s⟩
  have cap':points G≤2^(n0 s+1):=by rw [←dim];exact cap
  simpa only [bins,dim] using NativeDfsProbe.separated f (PermissionModulusLift.monic s) (real_degree s) (budget G) 1 (points G) bpos (by decide) cap'
variable {B r a n:ℕ} {N:Net (WordAt (inputSize G) (budget G))}
  (F:Packing N a B) (O:Ownership F 0 r) (s:Symbols B r) (live:0<a)
def slot (β:Address s 0 n) (z:WordAt (inputSize G) (budget G)):=∏g,contraction (SelectedRecurrence.childNet s live (Kernel.last a) z F O β g)
include regular in
theorem interpolated (large:4≤appendixDepth (inputSize G)) (pr:Printed O.tiles s) (β:Address s 0 n):
    let x:=fun j:Fin (points G)=>bins (inputSize G) (budget G) j.val
    let f:=slot G F O s live β;let Q:=NativeProbes.interpolate x (fun j=>f (x j))
    Q.natDegree≤budget G ∧ (∀z,Q.eval z=f z) ∧
      Q.coeff 1=∑j,(NativeProbes.basis x j).coeff 1*f (x j):=by
  let b:=budget G;let ss:=inputSize G;let x:=fun j:Fin (points G)=>bins ss b j.val
  obtain ⟨p,_,_,cap⟩:=available G regular large
  have sep:=separated G p cap
  obtain ⟨P,lt,all_⟩:=ProbePolynomials.whole s live (Kernel.last a) (into ss b) b (nil ss b) F O pr (PermissionUniversalRight.active live) β
  have copy:NativeProbes.interpolate x (fun j=>slot G F O s live β (x j))=P:=by
    have data:(fun j=>slot G F O s live β (x j))=fun j=>P.eval (x j):=funext (fun j=>(all_ _).symm)
    rw [data];exact interpolate_exact x sep P (Nat.lt_succ_of_le lt)
  refine ⟨copy ▸ lt,fun z=>copy ▸ all_ z,?_⟩
  unfold NativeProbes.interpolate;rw [finset_sum_coeff];apply Finset.sum_congr rfl;intro j _
  rw [coeff_C_mul];ring
end Paper7.FourCloneMoment.TenMenu
#print axioms Paper7.FourCloneMoment.TenMenu.available
#print axioms Paper7.FourCloneMoment.TenMenu.interpolated
