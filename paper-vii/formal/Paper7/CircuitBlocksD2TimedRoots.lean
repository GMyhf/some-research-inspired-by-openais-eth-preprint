import Paper7.CircuitBlocksD2OriginalScale
import Paper7.NativeDfsOriginalRate

/-! Instantiate both D2 residue engines with the proved whole-tree D1
ordinary machine. No bound on the polynomial truncation length ell is
needed, since the actual request length enters the polynomial. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeDfsActive NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Direct.Problem.valid FileCall.Returns Fields.word

theorem timed_roots:TimedRoots:=by
  intro D o
  obtain ⟨Z,z,A,e,K,run_⟩:=History.timed D o 1 1
  let J:=gainPad K
  refine ⟨Z,z,J*A,e,4096,(K:ℝ),Nat.cast_nonneg _,?_⟩
  intro h T W actual entries_
  have scale:h.g.E≤h.g.s:=actual.scale.symm ▸ Nat.le_max_right ..
  have precision:h.g.p≤1*(h.g.s+1):=by rw [actual.precision,one_mul];omega
  obtain ⟨t,clk,ok⟩:=run_ h T W actual.limits precision entries_
  let P:=A*(h.source.length+1)^e
  have jj:0<J:=gainPad_pos _
  have cap:P≤J*A*(h.source.length+1)^e:=(Nat.le_mul_of_pos_left P jj).trans_eq (Nat.mul_assoc ..).symm
  have fee:=gain_at_source K h actual
  change Rate.gain K h.g.s h.g.delta≤(J:ℝ)*Rate.gain K h.g.E h.g.delta at fee
  have start:(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*Rate.gain K h.g.s h.g.delta:=by
    simpa only [Nat.cast_add,Nat.cast_one,add_comm (T:ℝ) 1] using clk
  refine ⟨t,?_,space_mono ok (Nat.add_le_add_right cap _)⟩
  apply (start.trans (mul_le_mul_of_nonneg_left fee (mul_nonneg (Nat.cast_nonneg _) (by positivity)))).trans_eq
  change (P:ℝ)*(1+(T:ℝ))*((J:ℝ)*Rate.gain K h.g.E h.g.delta)=
    ((J*A*(h.source.length+1)^e:ℕ):ℝ)*(1+(T:ℝ))*Rate.gain K h.g.E h.g.delta
  unfold P;push_cast;ring
end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.timed_roots

