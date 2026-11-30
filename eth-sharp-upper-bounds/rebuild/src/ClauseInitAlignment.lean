import ClauseBasisLive
import ClauseBasisSemantics

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.Greedy ETHSharpOuter.BinaryGreedyRank ETHSharpOuter.BinaryCode
open ETHSharpOuter.PhysicalGreedy.Rounds

noncomputable def selectedFrameData {k q : Nat} (s : MeasuredHistory k)
    (hm : 0<s.B) (e : Fin q ≃ Rows s.table.clauses.length s.B) :
    List (List s.table.Digit) :=
  s.table.basisFrames s.cap (List.ofFn fun i=>
    positiveRows s.table.clauses.length s.B s.table.inhabitedBank hm (e i))

open Classical in
theorem actual_ranked_count_identified {k q : Nat} (s : MeasuredHistory k) (hm : 0<s.B)
    (e : Fin q ≃ Rows s.table.clauses.length s.B)
    (h : 0<(2*s.table.clauses.length)^s.packet.slots)
    (j : Nat)
    (stored : s.accepted = mathematicalWinners h s.table.violated s.table.satCount
      (s.table.initiallyBad (positiveRows s.table.clauses.length s.B s.table.inhabitedBank hm)) j)
    (menu : ∀ i∈s.candidate::s.accepted,i<(2*s.table.clauses.length)^s.packet.slots) :
    let Q := positiveRows s.table.clauses.length s.B s.table.inhabitedBank hm
    zeroCount (withBasisScore s (selectedFrameData s hm e)) =
      semanticScore h s.table.violated s.table.satCount (s.table.initiallyBad Q) j s.candidate := by
  dsimp only
  unfold withBasisScore
  change zeroCount (queryJoin s.table.n ((selectedFrameData s hm e).map s.table.rowTerms)
    (((s.candidate::s.accepted).map
      (fun r=>s.table.radixWord s.packet.slots r s.cap)).map s.table.rowTerms)) = _
  rw [List.map_map]
  unfold selectedFrameData
  let Q := positiveRows s.table.clauses.length s.B s.table.inhabitedBank hm
  have admissible : ∀ i∈[s.candidate]++
      mathematicalWinners h s.table.violated s.table.satCount (s.table.initiallyBad Q) j,
      i<(2*s.table.clauses.length)^s.packet.slots := by
    intro i hi
    apply menu i
    rw [stored]
    exact hi
  have H := basis_ranked_count s.table s.cap e Q h j [s.candidate] admissible
  rw [stored]
  dsimp only at H
  simp only [List.singleton_append] at H
  refine H.trans ?_
  unfold semanticScore residualScore
  rw [←Finset.sum_filter]
  simp [Q]

open Classical in
theorem actual_terminal_count_identified {k q : Nat} (s : FinalJob k) (hm : 0<s.req.B)
    (e : Fin q ≃ Rows s.req.table.clauses.length s.req.B)
    (h : 0<(2*s.req.table.clauses.length)^s.req.packet.slots)
    (nPos : 0<s.req.table.n)
    (stored : s.req.accepted = mathematicalWinners h s.req.table.violated s.req.table.satCount
      (s.req.table.initiallyBad (positiveRows s.req.table.clauses.length s.req.B
        s.req.table.inhabitedBank hm)) (3*s.req.table.n))
    (menu : ∀ i∈s.req.accepted,i<(2*s.req.table.clauses.length)^s.req.packet.slots) :
    zeroCount (withBasisFinal s (selectedFrameData s.req hm e)) = s.req.table.satCount := by
  unfold withBasisFinal
  change zeroCount (queryJoin s.req.table.n
    ((selectedFrameData s.req hm e).map s.req.table.rowTerms)
    ((s.req.accepted.map (fun r=>s.req.table.radixWord s.req.packet.slots r s.req.cap)).map
      s.req.table.rowTerms)) = _
  rw [List.map_map]
  unfold selectedFrameData
  rw [stored]
  exact basis_terminal_correct s.req.table nPos s.req.B hm s.req.cap e h
    (fun r hr=>menu r (stored.symm ▸ hr))

open Classical in
theorem configured_accepted_identified {k q : Nat} (s : MeasuredHistory k) (hm : 0<s.B)
    (e : Fin q ≃ Rows s.table.clauses.length s.B)
    (h : 0<(2*s.table.clauses.length)^s.packet.slots) (j top : Nat)
    (stored : s.accepted = mathematicalWinners h s.table.violated s.table.satCount
      (s.table.initiallyBad (positiveRows s.table.clauses.length s.B s.table.inhabitedBank hm)) j)
    (sentinel : ∀ t<j, semanticScore h s.table.violated s.table.satCount
      (s.table.initiallyBad (positiveRows s.table.clauses.length s.B s.table.inhabitedBank hm)) t 0 < top) :
    let score := semanticScore h s.table.violated s.table.satCount
      (s.table.initiallyBad (positiveRows s.table.clauses.length s.B s.table.inhabitedBank hm))
    let frame := configured s.table.n (s.table.w+1) (s.table.n+1)
      ((2*s.table.clauses.length)^s.packet.slots) top s.rawCNF
      (basisPayload s (selectedFrameData s hm e)) score j
    frame.accepted = s.acceptedWord := by
  dsimp only
  change emitAccepted (s.table.w+1) ((2*s.table.clauses.length)^s.packet.slots) top
    (semanticScore h s.table.violated s.table.satCount
      (s.table.initiallyBad (positiveRows s.table.clauses.length s.B s.table.inhabitedBank hm)))
    j = _
  rw [exact_history _ _ _ _ _ _ _ sentinel]
  unfold MeasuredHistory.acceptedWord
  rw [encode_winners_serial,stored]

#print axioms configured_accepted_identified
#print axioms actual_ranked_count_identified
#print axioms actual_terminal_count_identified
end SharpETH.GeneralSender.ClauseBank






