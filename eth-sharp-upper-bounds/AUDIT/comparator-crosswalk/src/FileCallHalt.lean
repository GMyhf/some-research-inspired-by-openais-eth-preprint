import FileCallMiddle
namespace SharpETH.Crosswalk.Native
open SharpETH.Crosswalk.Machine
open OAI.Algorithms.SubexponentialSAT Computation SqrtLogSpace
open Turing Paper7.ReductionLanguages Paper7.WordSimulation Paper7.CircuitLanguages.Relativized
open Paper7.NativeDfsControl Paper7.NativeDfsControl.Routines
noncomputable section
theorem admin_halt (m : PrimitiveMachine) (e : LocatedCfg m) (p : Fin m.stateCount)
    (hs:e.config.state=.inr p) (ha:m.transition p (e.config.tapes (m.scan p)).head=.inl true) :
    ∃f,locatedStep m e=some f ∧ f.config.state=.inl true ∧ f.config.tapes=e.config.tapes ∧ f.position=e.position := by
  let cfg : m.Cfg := ⟨.inl true,e.config.tapes⟩
  have st:m.step e.config=some cfg:=by simp only [PrimitiveMachine.step,hs,ha];rfl
  have h:locatedStep m e=some (e.monitor cfg):=by unfold locatedStep;rw [st];rfl
  refine ⟨_,h,?_,?_,locatedStep_position_halt h hs ha⟩ <;> simp only [LocatedCfg.monitor_config,cfg]

/-- Includes the administrative success halt. A composed controller may replace
this very transition (and only it) by its output phase. No SAT answer is
represented by this administrative Boolean. -/
theorem filecall_complete (R : Routine) (x y : Input) (t W : ℕ)
    (rets : FileCall.Returns R.device R.out x y t W) (c : LocatedCfg (hardware R))
    (init : initial R x c) :
    ∃n≤block R.device.k*t+R.device.k*2+1,∃f : LocatedCfg (hardware R),
      Trace (locatedStep (hardware R)) n c f ∧ f.config.state=.inl true ∧
      (∀ b:Fin 2, f.position (finProdFinEquiv (R.out,b))=0) ∧
      (∀(b:Fin 2) (z:ℤ), ((f.config.tapes (finProdFinEquiv (R.out,b))).nth z).getD false=RawWriter.sourceCell y z b) ∧
      ∀ v d, v≤n → Trace (locatedStep (hardware R)) v c d → Radius (W+block R.device.k) d := by
  obtain ⟨j,hj,e,tr,⟨p,hs,ha⟩,ep,out,rad⟩:=filecall_middle R x y t W rets c init
  obtain ⟨f,hf,stop,tf,pf⟩:=admin_halt _ e p hs ha
  have one : Trace (locatedStep (hardware R)) 1 e f := .cons hf (.refl _)
  have er:=rad _ e le_rfl tr
  have fr:Radius (W+block R.device.k) f := by intro i;rw [pf];exact er i
  refine ⟨block R.device.k*j+R.device.k*2+1,?_,f,tr.trans one,stop,?_,?_,?_⟩
  · have:=Nat.mul_le_mul_left (block R.device.k) hj;omega
  · intro b;rw [pf];exact ep b
  · intro b z;rw [tf];exact out b z
  · apply trace_prefix_bound_trans tr rad
    intro v d hv ht
    rcases (show v=0 ∨ v=1 by omega) with h|h
    · subst v; have hd:=trace_same_length_unique ht (.refl e); exact hd.symm ▸ er
    · subst v; have hd:=trace_same_length_unique ht one; exact hd.symm ▸ fr
end
end SharpETH.Crosswalk.Native
#print axioms SharpETH.Crosswalk.Native.filecall_complete
