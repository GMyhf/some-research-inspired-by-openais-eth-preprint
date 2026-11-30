import Paper7.FourCloneMomentTenMenu
import Paper7.NativeGraphOriginalSize

/-! Pay for interpolation from the actually returned 10M-bit native
registers. The ordinary machine reads the finite-basis files at the
printed extension and returns coefficient arrays 0 and 1. -/
noncomputable section
namespace Paper7.FourCloneMoment.TenMenu
open CNF Label OriginalFile PaperRing FinitePrecision
  NativeDfsLagrange NativeDfsLagrange.Original PermissionModulusSchedule
  PermissionJetRingRegisters NativeGraphQuery CircuitLanguages CircuitLanguages.Preparation
  ReductionLanguages WordSimulation.MultiTape.CounterCode.Stmt.Emitter
open scoped Polynomial Classical
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
abbrev Tiny:=WordAt (inputSize G) (budget G)
def extend (y:Fin (points G)→Tiny G) (j:ℕ):Tiny G:=if h:j<points G then y ⟨j,h⟩ else 0
def sampleFile (y:Fin (points G)→Tiny G):Input:=
  let s:=inputSize G;let q:=budget G;let N:=points G
  RawFamily.binarySource (by decide:5≤252) (params s q 1 N 2) (samples s q 1 N (extend G y))
def sampleBound (s q N:ℕ):=8*(s+q+1+N+2+q*PermissionModulusSchedule.degree s*N+1)
omit [DecidableEq V] in
theorem file_length (y:Fin (points G)→Tiny G):(sampleFile G y).1=sampleBound (inputSize G) (budget G) (points G):=by
  rw [sampleFile,wire_size];simp only [samples,vector_length,NativeJetStore.size,Nat.one_mul]
  change 8*((0+inputSize G+budget G+1+points G+2)+_*_+1)=_;unfold sampleBound;ring
include reg in
theorem written:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
    ∀(_large:4≤PermissionSchedule.appendixDepth (inputSize G)) (y:Fin (points G)→Tiny G),
      let s:=inputSize G;let q:=budget G
      let Q:=NativeProbes.interpolate (fun j:Fin (points G)=>bins s q j.val) y
      Fields.bits (f (sampleFile G y))=vectors q 1 (PermissionModulusSchedule.degree s) 2 (fun j=>array _ (PermissionModulusLift.monic s) (real_degree s) (Q.coeff j)):=by
  obtain ⟨D,o,f,A,e,clk,work⟩:=NativeDfsLagrange.Original.original
  refine ⟨D,o,f,A,e,clk,?_⟩;intro large y
  have cap:=available G reg large
  have result_:=work (inputSize G) (budget G) 1 (points G) 2 cap.1 (by decide) (Nat.succ_pos _) cap.2.2.2 (extend G y)
  simpa only [sampleFile,bins,extend,dif_pos (Fin.isLt _)] using result_
include reg in
theorem poly_size (y:Fin (points G)→Tiny G):(sampleFile G y).1≤4096*(M G+1)^3:=by
  let m:=M G;let s:=inputSize G
  have n:=CNF.original_numbers G reg
  have l:PermissionModulusSchedule.degree s≤4*(s+2):=Nat.mul_le_mul_left _ (bounds s).2.2.2
  have h:s≤m:=by dsimp only [s,m,M] at *;omega
  rw [file_length];change 8*(s+10*m+1+(10*m+1)+2+(10*m)*PermissionModulusSchedule.degree s*(10*m+1)+1)≤_
  have a:=Nat.mul_le_mul (Nat.mul_le_mul_left (10*m) l) (le_refl (10*m+1))
  have b:=Nat.mul_le_mul (Nat.mul_le_mul_left (10*m) (Nat.mul_le_mul_left 4 (Nat.add_le_add_right h 2))) (le_refl (10*m+1))
  change _≤4096*(m+1)^3;nlinarith only [a,b,h,Nat.zero_le m,Nat.zero_le (m^2)]
end Paper7.FourCloneMoment.TenMenu
#print axioms Paper7.FourCloneMoment.TenMenu.written
#print axioms Paper7.FourCloneMoment.TenMenu.poly_size
