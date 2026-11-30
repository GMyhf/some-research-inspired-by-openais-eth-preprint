import Paper7.RegionDemandD1Meter
import Paper7.RegionDemandPairBudget
import Paper7.CircuitBlocksD2OriginalScale
/-! The original seven-field root, its real mesh decision, the exported
zero basis coordinate of every jet entry, and the original edge/degree
rate, all in the same stack as its external signed tensor. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D1Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsActive NativeDfsActive.History NativeDfsActive.Control
open CircuitBlocks.Boundary.Monomial.SourceGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames

def RawSite (self node:ℕ):=CallSite Direct.Problem.source (fun h=>wrap .node h.g.start.source) Direct.Problem.out
  (fun h=>Event.complete h.answer) node self

theorem raw_site (self node:ℕ):Nonempty (RawSite self node):=by
  have pre:Prints Direct.Problem.source (fun h=>wrap .node h.g.start.source):=wrapped .node (OriginalGraph.boot.reindex Direct.Problem.g)
  exact Frames.split _ _ _ _ _ _ pre.computes (Direct.Problem.exported.tag true).computes

attribute [local irreducible] Direct.Problem.source Direct.Problem.out Direct.Problem.answer
set_option maxHeartbeats 750000 in
theorem Core.raw {ops:Fin n→Routine} {i leaf ext self:Fin n} (u:Core ops i leaf ext 1) (m:Table ops)
    (site:RawSite self i) (selected:ops self=site.routine):
    ∃A e K:ℕ,∀(h:Direct.Problem) (M W F depth:ℕ),ActualRoot h→let P:=A*(h.source.length+1)^e
    P≤M→P≤W→Entries m.routine ext M W F depth h→
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(F:ℝ))*Rate.gain K h.g.E h.g.delta ∧
    Suspend.Run m.routine M W t (h.g.E+depth+4) (enter self h.source) h.answer:=by
  obtain ⟨k,B,b,run_⟩:=u.metered m 1
  obtain ⟨J,j,wrap_⟩:=call_complete m self i site selected
  let k':=2*k+Rate.localFactor 1 1;let pad:=gainPad k'
  let main:=fun n=>B*(n+1)^b;let ext_:=fun n=>J*(n+n*(4*(n+2))*n+1)^j
  have poly:PolyBound (fun n=>(2*ext_ n+main n)*pad):=by
    dsimp only [ext_,main];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,fees⟩:=poly;refine ⟨A,e,k',?_⟩;intro h M W F depth actual;dsimp only;intro frame work valid
  let d:=h.source.length;let P:=A*(d+1)^e;let Y:=main d;let H:=J*(h.source.length+h.out.length+1)^j
  let count:=Rate.clock k h.g.s (h.g.s/h.g.delta).log2 0;let X:=Rate.localTime Y F (Rate.localFactor 1 1) h.g.s h.g.delta
  let g:=Rate.gain k' h.g.s h.g.delta;let result:=Rate.gain k' h.g.E h.g.delta
  have cap:H≤ext_ d:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left h.out_bound d) 1) _)
  have padpos:0<pad:=gainPad_pos _
  have base:(2*ext_ d+Y)*pad≤P:=fees d
  have all_:2*ext_ d+Y≤P:=(Nat.le_mul_of_pos_right _ padpos).trans base
  have bytes:P≤M:=frame;have space_:P≤W:=work
  have s:h.g.E≤h.g.s:=actual.scale.symm ▸ Nat.le_max_right ..
  have pr:h.g.p≤1*(h.g.s+1):=by rw [actual.precision,one_mul];omega
  have body:=run_ h M W F depth actual.limits pr (show Y≤M by omega) (show Y≤W by omega) valid
  have done_:=wrap_ h M W (count*X) _ (show H≤M by omega) (show H≤W by omega) body
  have clk:(count:ℝ)≤Rate.gain (2*k) h.g.s h.g.delta:=Rate.root_clock _ _ _ actual.limits.positive (actual.limits.positive.trans_le actual.limits.degreeSize)
  have inside:((count*X:ℕ):ℝ)≤(Y:ℝ)*(1+(F:ℝ))*g:=by
    rw [Nat.cast_mul]
    have lower:=Rate.local_le Y F (Rate.localFactor 1 1) h.g.s h.g.delta
    apply (mul_le_mul clk lower (Nat.cast_nonneg _) (zero_le_one.trans (Rate.gain_one ..))).trans_eq
    rw [show g=Rate.gain (2*k) h.g.s h.g.delta*Rate.gain (Rate.localFactor 1 1) h.g.s h.g.delta from (Rate.gain_add ..).symm]
    push_cast;ring
  have one:1≤(1+(F:ℝ))*g:=one_le_mul_of_one_le_of_one_le (by linarith only [Nat.cast_nonneg (α:=ℝ) F]) (Rate.gain_one ..)
  have flat:(2*(H:ℝ))≤(2*(H:ℝ))*(1+F)*g:=by rw [mul_assoc];exact le_mul_of_one_le_right (by positivity) one
  have scaled:g≤(pad:ℝ)*result:=gain_at_source k' h actual
  have bound:(2*H+Y)*pad≤P:=(Nat.mul_le_mul_right pad (Nat.add_le_add_right (Nat.mul_le_mul_left 2 cap) Y)).trans base
  refine ⟨2*H+count*X,?_,done_.weaken le_rfl (by omega)⟩
  have root:((2*H+count*X:ℕ):ℝ)≤((2*H+Y:ℕ):ℝ)*(1+(F:ℝ))*g:=by
    push_cast;rw [Nat.cast_mul] at inside;rw [add_mul,add_mul];exact add_le_add flat inside
  apply (root.trans (mul_le_mul_of_nonneg_left scaled (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (Nat.cast_nonneg _))))).trans
  have rewrite_:((2*H+Y:ℕ):ℝ)*(1+(F:ℝ))*((pad:ℝ)*result)=(((2*H+Y)*pad:ℕ):ℝ)*(1+F)*result:=by push_cast;ring
  rw [rewrite_]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity)) (zero_le_one.trans (Rate.gain_one ..))

end Paper7.RegionHierarchy.Deployment.Demand.D1Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D1Frames.Core.raw
