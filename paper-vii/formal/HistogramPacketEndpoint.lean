import HistogramNativeCompose

/-! Explicit alternative stopping point on precisely the same histogram route
as compact_chronological_count. The physical output is the complete high
packet word, before the Lucas receiver, with the same compact exponential
and polynomial workspace. No oracle access to that packet is an input. -/
noncomputable section
set_option maxHeartbeats 2500000
namespace Paper7.DiagonalCompose.HistogramNativeCompose
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.Direct
open CircuitLanguages Preparation ReductionLanguages
open MeasuredEdges MeasuredEdges.ChronologyPhysical ChronologicalConcrete
open HistogramFastCompose DiagonalClockAudit

theorem compact_chronological_packet (rank p H dt : Nat) (full : Bool) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e K : Nat, ∀ q : SignedThree,
      let h:=ChronologicalConcrete.exactProblem p H dt full q
      ∃ t : Nat, (t:ℝ)≤(polynomialFee C e q:ℝ)*
          Rate.gain K (max 1 h.g.E) (ChronologyFastHeader.positiveDegree h) ∧
        FileCall.Returns Z o (Fields.word (signedBytes q))
          (Fields.word (targetWord rank p H dt full q)) t (polynomialFee C e q) := by
  let h:=HistogramActualDispatch.problem p H dt full
  have printed := HistogramActualDispatch.query p H dt full
  have actual (q:SignedThree) : (h q).answer=HistogramPostPublic.bank q :=
    HistogramRowSemantics.native_histogram_answer q p H dt full
  have word := HistogramPostPublic.raw_to_target rank p H dt full (fun q=>(h q).answer) actual
  have post : Prints (fun q=>Files.pair (h q).answer (signedBytes q)) (targetWord rank p H dt full) :=
    word
  obtain ⟨D,d,c,a,leaf⟩:=HistogramActualDispatch.leaf p H dt full
  obtain ⟨M,m,A,e,K,dfs⟩ := History.timed D d 1 2
  obtain ⟨Z,o,B,b,finish⟩ := callback printed post M m
  let N:=fun q:SignedThree=>(signedBytes q).length
  let R:=fun q:SignedThree=>(h q).source.length
  let L:=fun q:SignedThree=>(h q).g.ell*(h q).g.p
  let T:=fun q:SignedThree=>c*(Dispatch.peakRequest (h q)+1)^a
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
  obtain ⟨v,hv,native⟩ := dfs (h q) (T q) (T q)
    (HistogramFastHeader.nativeBounds _ (HistogramActualDispatch.inputRows p H dt full q))
    (HistogramFastHeader.nativeCap _ (HistogramActualDispatch.inputRows p H dt full q))
    (leaf q)
  obtain ⟨t,forward,ret⟩ := finish q v (P q+4096*T q) native
  rw [answer_bytes] at forward ret
  have nb : t≤Q q+v := forward
  have nbR : (t:ℝ)≤(Q q:ℝ)+(v:ℝ) := by exact_mod_cast nb
  have ht : (t:ℝ)≤(Q q:ℝ)+(P q:ℝ)*(T q+1:Nat)*Rate.gain K (h q).g.s (h q).g.delta :=
    nbR.trans (add_le_add_left hv _)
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

#print axioms compact_chronological_packet
end Paper7.DiagonalCompose.HistogramNativeCompose
