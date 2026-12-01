import NativeRunBridge
import Paper7.NativeDfsFiniteDispatch

/-! The time/space hypotheses below are exactly the public FileCall.Returns
fields. We explicitly start at the installed physical-input boundary. -/
namespace SharpETH.Crosswalk.Native
open SharpETH.Crosswalk.Machine
open OAI.Algorithms.SubexponentialSAT Computation SqrtLogSpace
open Turing Paper7.ReductionLanguages Paper7.WordSimulation Paper7.CircuitLanguages.Relativized
open Paper7.NativeDfsControl Paper7.NativeDfsControl.Routines
noncomputable section
def inputSeed (R : Routine) : Fin R.device.k := ⟨0,by have:=R.out.isLt;omega⟩
abbrev hardware (R : Routine) := machine (native R.device.machine R.device.control (inputSeed R))
def initial (R : Routine) (x : Input) (c : LocatedCfg (hardware R)) : Prop :=
  Boundary R.device.machine R.device.control (inputSeed R) (R.device.initial x) c

/-- A complete source Return physically reaches the unique halt-dispatch (not yet
terminal) state of this finite primitive implementation. Every output file bit
and every intermediate primitive head is covered by the same run. The output
location may differ from the official output channel; a final renderer is separate. -/
theorem filecall_middle (R : Routine) (x y : Input) (t W : ℕ)
    (rets : FileCall.Returns R.device R.out x y t W) (c : LocatedCfg (hardware R))
    (init : initial R x c) :
    ∃j≤t,∃e : LocatedCfg (hardware R),
      Trace (locatedStep (hardware R)) (block R.device.k*j+R.device.k*2) c e ∧
      (∃ p, e.config.state=.inr p ∧
        (hardware R).transition p (e.config.tapes ((hardware R).scan p)).head=.inl true) ∧
      (∀ b:Fin 2, e.position (finProdFinEquiv (R.out,b))=0) ∧
      (∀(b:Fin 2) (z:ℤ), ((e.config.tapes (finProdFinEquiv (R.out,b))).nth z).getD false=RawWriter.sourceCell y z b) ∧
      ∀ v d, v≤block R.device.k*j+R.device.k*2 → Trace (locatedStep (hardware R)) v c d → Radius (W+block R.device.k) d := by
  obtain ⟨halted,origin,file,span⟩:=rets
  obtain ⟨j,hj,e,T,hT,tr,ea,hd,rad⟩:=stopped_middle R.device.machine R.device.control (inputSeed R)
    (R.device.initial x) c init t W halted span
  rcases ea with ⟨state_,tapes_,positions_⟩
  refine ⟨j,hj,e,tr,⟨_,state_,?_⟩,?_,?_,rad⟩
  · simp only [SharpETH.Crosswalk.Machine.machine,Equiv.symm_apply_apply,tick,rd,maxIx,lt_self_iff_false,hd]
    rfl
  · intro b;rw [positions_];simpa [pheads,lane] using origin
  · intro b z
    rw [tapes_]
    have rep:=hT (finProdFinEquiv (R.out,b)) z
    simpa only [lane,Equiv.symm_apply_apply,origin,zero_add,file] using rep
end
end SharpETH.Crosswalk.Native
#print axioms SharpETH.Crosswalk.Native.filecall_middle
