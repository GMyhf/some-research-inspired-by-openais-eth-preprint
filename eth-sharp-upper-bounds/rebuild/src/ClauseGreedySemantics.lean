import ClauseRadixSemantics
import ClauseRealTerminalABI

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.Greedy ETHSharpOuter.BinaryGreedyRank ETHSharpOuter.BinaryCode
open ETHSharpOuter.PhysicalGreedy.Rounds

theorem filter_full_count {X : Type*} [Fintype X] [DecidableEq X]
    (S T : X → Prop) [DecidablePred S] [DecidablePred T]
    (h : ∀ x, S x → T x) :
    (Finset.univ.filter T).card =
      (Finset.univ.filter S).card + ((Finset.univ.filter fun x=>¬ S x).filter T).card := by
  classical
  have disj : Disjoint (Finset.univ.filter S)
      ((Finset.univ.filter fun x=>¬ S x).filter T) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hb.1 ha
  rw [← Finset.card_union_of_disjoint disj]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  exact ⟨fun ht=>by by_cases hs:S a; exact Or.inl hs; exact Or.inr ⟨hs,ht⟩,
    fun ht=>ht.elim (h a) And.right⟩

theorem winners_filter {X : Type*} {m p : Nat} (h : 0<(2*m)^p)
    (vs : X → Fin m → Bool) (sat : Nat) (I : Finset X) (j : Nat) :
    rankedResidual h vs sat I j = I.filter (fun x =>
      (mathematicalWinners h vs sat I j).all (fun r=>decide (rowPass (vs x) (trialAt m p h r)))) := by
  induction j with
  | zero => simp [rankedResidual,mathematicalWinners]
  | succ j ih =>
    rw [rankedResidual,rankedNext,mathematicalWinners]
    change (rankedResidual h vs sat I j).filter (fun x=>rowPass (vs x)
      (trialAt m p h (selectAll (semanticScore h vs sat I j) ((2*m)^p)).1)) = _
    rw [ih]
    ext a
    simp only [Finset.mem_filter,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
    tauto

theorem full_common_zero_count {X : Type*} [Fintype X] [DecidableEq X]
    {m p : Nat} (h : 0<(2*m)^p) (vs : X → Fin m → Bool) (S : X → Prop)
    [DecidablePred S] (sat : Nat) (I : Finset X)
    (hs : sat = (Finset.univ.filter S).card)
    (hi : I = Finset.univ.filter (fun x=>¬ S x))
    (hv : ∀ x, S x → ∀ z, vs x z = false)
    (j : Nat) (cand : List Nat) :
    (Finset.univ.filter (fun x : X=> (cand ++ mathematicalWinners h vs sat I j).all
      (fun r=>decide (rowPass (vs x) (trialAt m p h r))))).card =
    sat + ((rankedResidual h vs sat I j).filter (fun x=>
      cand.all (fun r=>decide (rowPass (vs x) (trialAt m p h r))))).card := by
  let T := fun x => (cand ++ mathematicalWinners h vs sat I j).all
    (fun r=>decide (rowPass (vs x) (trialAt m p h r))) = true
  have stay (x : X) (sx : S x) : T x := by
    unfold T
    have hz : vs x = (fun _=>false) := funext (hv x sx)
    simp [hz,List.all_eq_true,rowPass_satisfying]
  rw [show (Finset.univ.filter (fun x : X=> (cand ++ mathematicalWinners h vs sat I j).all
      (fun r=>decide (rowPass (vs x) (trialAt m p h r))))).card =
      (Finset.univ.filter T).card from rfl]
  rw [filter_full_count S T stay, ← hs, ← hi, winners_filter]
  apply congrArg (fun F : Finset X=>sat+F.card)
  ext a
  simp only [Finset.mem_filter,T,List.all_append,Bool.and_eq_true]
  tauto

def MeasuredHistory.scoreObject {k} (s : MeasuredHistory k) :=
  s.table.plainQuery s.packet.history.frames

theorem scored_row_equals_semantic {k} (s : MeasuredHistory k)
    (h : 0<(2*s.table.clauses.length)^s.packet.slots)
    (S : Finset (Fin s.table.n) → Prop) [DecidablePred S]
    (sat : Nat) (I : Finset (Finset (Fin s.table.n)))
    (hs : sat = (Finset.univ.filter S).card)
    (hi : I = Finset.univ.filter (fun x=>¬ S x))
    (hv : ∀ x, S x → ∀ z, s.table.violated x z=false)
    (j : Nat) (hst : s.accepted=mathematicalWinners h s.table.violated sat I j)
    (in_menu : ∀ r∈s.candidate::s.accepted, r<(2*s.table.clauses.length)^s.packet.slots) :
    zeroCount s.scoreObject =
      semanticScore h s.table.violated sat I j s.candidate := by
  change zeroCount (s.table.plainQuery
    ((s.candidate::s.accepted).map (fun r=>s.table.radixWord s.packet.slots r s.cap))) = _
  rw [exact_common_zero _ _ h (s.candidate::s.accepted) in_menu,hst]
  have z := full_common_zero_count h s.table.violated S sat I hs hi hv j [s.candidate]
  rw [show [s.candidate] ++ mathematicalWinners h s.table.violated sat I j =
    s.candidate :: mathematicalWinners h s.table.violated sat I j from rfl] at z
  rw [z]
  unfold semanticScore residualScore
  rw [← Finset.sum_filter]
  simp

theorem final_rows_equal_semantic {k} (s : FinalJob k)
    (h : 0<(2*s.req.table.clauses.length)^s.req.packet.slots)
    (S : Finset (Fin s.req.table.n) → Prop) [DecidablePred S]
    (sat : Nat) (I : Finset (Finset (Fin s.req.table.n)))
    (hs : sat = (Finset.univ.filter S).card)
    (hi : I = Finset.univ.filter (fun x=>¬ S x))
    (hv : ∀ x, S x → ∀ z, s.req.table.violated x z=false)
    (j : Nat) (hst : s.req.accepted=mathematicalWinners h s.req.table.violated sat I j)
    (in_menu : ∀ r∈s.req.accepted, r<(2*s.req.table.clauses.length)^s.req.packet.slots) :
    zeroCount s.exactQuery = sat+(rankedResidual h s.req.table.violated sat I j).card := by
  unfold FinalJob.exactQuery
  rw [exact_common_zero _ _ h s.req.accepted in_menu,hst]
  simpa using full_common_zero_count h s.req.table.violated S sat I hs hi hv j []

theorem encode_winners_serial (rw : Nat) (rs : List Nat) :
    encodeWinners rw rs =
      SharpUpper.Canonical.serial (rs.map (Paper7.NativeDfsLeaf.MaskFile.mask rw)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, SharpETH.GeneralSender.Radix.History.serial_cons, encodeWinners, ih]

#print axioms scored_row_equals_semantic
#print axioms final_rows_equal_semantic
#print axioms encode_winners_serial
#print axioms filter_full_count
#print axioms winners_filter
#print axioms full_common_zero_count
end SharpETH.GeneralSender.ClauseBank





