import HistogramFastCompose
import HistogramActualDispatch
import HistogramRowSemantics
import HistogramPostPublic
import Paper7.NativeDfsArchiveBudget

/-! The §30.14 histogram algorithm from the signed input through the actual
ordinary DFS and the preserved chronological residue to the decoded answer.
The polynomial is in the original signed input length; the exponent uses
the compact physical graph scale, not any precision-padded replacement. -/
noncomputable section
set_option maxHeartbeats 2500000
namespace Paper7.DiagonalCompose.HistogramNativeCompose
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.Direct
open CircuitLanguages Preparation ReductionLanguages
open MeasuredEdges MeasuredEdges.ChronologyPhysical ChronologicalConcrete
open HistogramFastCompose
open DiagonalClockAudit

def polynomialFee (C e : Nat) (q : SignedThree) : Nat := C*((signedBytes q).length+1)^e

def SharpRun (h : SignedThree → Problem) : Prop :=
  ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e K : Nat, ∀ q,
    ∃ t : Nat, (t:ℝ) ≤ (polynomialFee C e q:ℝ)*Rate.gain K (h q).g.s (h q).g.delta ∧
      FileCall.Returns Z o (Fields.word (signedBytes q)) (Fields.word (countWord q)) t
        (polynomialFee C e q)

/-- No large cost is permitted in the leaf request once the initial
compact query has been physically written. -/
theorem peak_le (h : Problem) : Dispatch.peakRequest h ≤ 80*(h.source.length+1) := by
  let g:=h.g
  have d : g.descriptor.length≤Storage.R g := by
    unfold Storage.R OriginalGraph.source
    rw [NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.Product.pair_size]
    omega
  have e : g.E≤Storage.R g := (Storage.root_fields g).2.2.1
  have v:=Storage.vertex_budget g
  change 2*g.descriptor.length+2*(NativeDfsNetwork.Directory.charge (g.V+g.H) g.E+1)+
    g.E+2 ≤ 80*(Storage.R g+1)
  omega

/-- Absorb *all* prepared and returned lengths, leaf tariffs and ordinary
postprocessing into one polynomial in the signed input. Same time witness,
same decoded count, full workspace; the native exponential is untouched. -/
theorem reduce_cost (h : SignedThree → Problem) (c a : Nat)
    (printed : Prints signedBytes (fun q=>(h q).source))
    (clock : let T:=fun q=>c*(Dispatch.peakRequest (h q)+1)^a; CountedRun h T T) :
    SharpRun h := by
  let N:=fun q:SignedThree=>(signedBytes q).length
  let R:=fun q:SignedThree=>(h q).source.length
  let L:=fun q:SignedThree=>(h q).g.ell*(h q).g.p
  let T:=fun q:SignedThree=>c*(Dispatch.peakRequest (h q)+1)^a
  obtain ⟨Z,o,A,e,K,B,b,run⟩:=clock
  let P:=fun q:SignedThree=>A*(R q+1)^e
  let Q:=fun q:SignedThree=>B*(N q+L q+1)^b
  let J:=fun q:SignedThree=>Q q+P q*(T q+1)
  let S:=fun q:SignedThree=>Q q+(P q+4096*T q)
  have ins := Storage.Small.same N
  have source : Storage.Small N R := ins.written printed
  have first : Storage.Small N (fun q=>(h q).g.ell) :=
    source.of_le (fun q=>Direct.OriginalGraph.field_size (h q).g 6)
  have second : Storage.Small N (fun q=>(h q).g.p) :=
    source.of_le (fun q=>Direct.OriginalGraph.field_size (h q).g 5)
  have output : Storage.Small N L := first.mul second
  have peak : Storage.Small N (fun q=>Dispatch.peakRequest (h q)) :=
    ((Storage.Small.const N 80).mul (source.add (Storage.Small.const N 1))).of_le
      (fun q => peak_le (h q))
  have charged : Storage.Small N T := peak.polynomial c a
  have graph : Storage.Small N P := source.polynomial A e
  have extra : Storage.Small N Q := (ins.add output).polynomial B b
  have time : Storage.Small N J := extra.add (graph.mul (charged.add (Storage.Small.const N 1)))
  have space : Storage.Small N S := extra.add (graph.add ((Storage.Small.const N 4096).mul charged))
  obtain ⟨C,u,pay⟩:=time.add space
  refine ⟨Z,o,C,u,K,?_⟩
  intro q
  obtain ⟨t,ht,ret⟩:=run q
  let g:=Rate.gain K (h q).g.s (h q).g.delta
  have one : 1≤g := Rate.gain_one ..
  have money : J q+S q≤polynomialFee C u q := pay q
  have ptime : J q≤polynomialFee C u q := (Nat.le_add_right ..).trans money
  have ps : S q≤polynomialFee C u q := (Nat.le_add_left ..).trans money
  have hq : (Q q:ℝ)≤(Q q:ℝ)*g := le_mul_of_one_le_right (Nat.cast_nonneg _) one
  have envelope : (t:ℝ)≤(J q:ℝ)*g := calc
    (t:ℝ)≤(Q q:ℝ)+(P q:ℝ)*(T q+1:Nat)*g := ht
    _ ≤ (Q q:ℝ)*g+(P q:ℝ)*(T q+1:Nat)*g := add_le_add_right hq _
    _ = (J q:ℝ)*g := by simp only [J,Nat.cast_add,Nat.cast_mul,Nat.cast_one];ring
  exact ⟨t,envelope.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ptime) (zero_le_one.trans one)),
    space_mono ret ps⟩

/-- Concrete same-run §30.14 theorem: no assumed provider, callback,
histogram answer, polynomial-cost premise, or free decoder input. -/
theorem signed_native_count (rank p H dt : Nat) (full : Bool) :
    SharpRun (HistogramActualDispatch.problem p H dt full) := by
  let h:=HistogramActualDispatch.problem p H dt full
  have printed := HistogramActualDispatch.query p H dt full
  have actual (q:SignedThree) : (h q).answer=HistogramPostPublic.bank q :=
    HistogramRowSemantics.native_histogram_answer q p H dt full
  have post := HistogramPostPublic.raw_to_target rank p H dt full (fun q=>(h q).answer) actual
  obtain ⟨D,d,c,a,leaf⟩:=HistogramActualDispatch.leaf p H dt full
  let T:=fun q:SignedThree=>c*(Dispatch.peakRequest (h q)+1)^a
  apply reduce_cost h c a printed
  exact histogram_recursive_clock h rank p H dt full D d T T 1 2 printed
    (fun q=>HistogramFastHeader.nativeBounds _ (HistogramActualDispatch.inputRows p H dt full q))
    (fun q=>HistogramFastHeader.nativeCap _ (HistogramActualDispatch.inputRows p H dt full q))
    leaf _ post.computes (fun _ => rfl)

/-- The type of the headline explicitly displays the measured incidence
scale and the actual degree (including its standard empty-network floor). -/
theorem compact_chronological_count (rank p H dt : Nat) (full : Bool) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e K : Nat, ∀ q : SignedThree,
      let h:=ChronologicalConcrete.exactProblem p H dt full q
      ∃ t : Nat, (t:ℝ)≤(polynomialFee C e q:ℝ)*
          Rate.gain K (max 1 h.g.E) (ChronologyFastHeader.positiveDegree h) ∧
        FileCall.Returns Z o (Fields.word (signedBytes q))
          (Fields.word (BitStream.low (q.n+1) (normalCount q) [])) t (polynomialFee C e q) :=
  signed_native_count rank p H dt full

#print axioms peak_le
#print axioms reduce_cost
#print axioms signed_native_count
#print axioms compact_chronological_count
end Paper7.DiagonalCompose.HistogramNativeCompose
