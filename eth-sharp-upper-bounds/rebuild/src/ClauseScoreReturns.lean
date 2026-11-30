import ClauseFinalSender
import Mathlib.Data.Fintype.Powerset

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open SharpETH.Compact.NativeIncidenceEnvelope (Query)

/-- Add a physically produced B to an actual retained basis, without
changing or replacing a single basis payload bit. -/
theorem encode_basis_from_actual {α : Type} {src payload : α → Word}
    (B : α → Nat) (bp : Prints src (fun s=>tally (B s))) (raw : Prints src payload) :
    Prints src (fun s=>pair (tally (B s)) (payload s)) :=
  bp.both raw

/-- The caller must establish the count of the actual query and the chosen
width. Both are tied to the returned machine word, not merely a spec of D. -/
theorem ranked_score_returns (k : Nat) (basis limit : MeasuredHistory k → Word)
    (basisParameter : Prints basis (fun s=>tally s.B))
    (D : Decider) (d : Fin D.k) (cw score : MeasuredHistory k → Nat) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : Nat, ∀ s t W,
      FileCall.Returns D d (Fields.word s.scoreQuery)
        (Fields.word (mask (cw s) (score s))) t W →
      let src := rankedPort s.candidateWord (limit s) s.rawCNF (basis s) s.acceptedWord
      let P := C*(src.length+1)^e
      ∃ u ≤ P+1+t, FileCall.Returns Z o (Fields.word src)
        (Fields.word (mask (cw s) (score s))) u (max P W) :=
  attach_score_call (actual_ranked_score_sender k basis limit basisParameter) D d
    (fun s=>mask (cw s) (score s))

/-- The exact additional N(A) request after commitment, excluding any
internally synthesized candidate from the actual solver input. -/
theorem final_N_returns (k : Nat) (basis : FinalJob k → Word)
    (basisParameter : Prints basis (fun s=>tally s.req.B))
    (D : Decider) (d : Fin D.k) (cw count : FinalJob k → Nat) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : Nat, ∀ s t W,
      FileCall.Returns D d (Fields.word s.exactQuery.input)
        (Fields.word (mask (cw s) (count s))) t W →
      let src := retainedBody s.req.rawCNF (basis s) s.req.acceptedWord
      let P := C*(src.length+1)^e
      ∃ u ≤ P+1+t, FileCall.Returns Z o (Fields.word src)
        (Fields.word (mask (cw s) (count s))) u (max P W) :=
  attach_score_call (actual_final_exact_sender k basis basisParameter) D d
    (fun s=>mask (cw s) (count s))

#print axioms ranked_score_returns
#print axioms final_N_returns

/-- Semantic zero-count of the exact receiver rows; no evaluator assumed. -/
def zeroCount (q : Query) : Nat :=
  (Finset.univ.filter (fun a : Finset (Fin q.n) =>
    q.rows.all (fun row=>decide (supportCount a row % 2=0)))).card

theorem zeroCount_fits (q : Query) : zeroCount q < 2^(q.n+1) := by
  have b : zeroCount q ≤ 2^q.n := by
    unfold zeroCount
    apply (Finset.card_filter_le _ _).trans
    simp
  rw [pow_succ]
  have pos := Nat.two_pow_pos q.n
  omega

theorem final_exact_count_returns (k : Nat) (basis : FinalJob k → Word)
    (basisParameter : Prints basis (fun s=>tally s.req.B))
    (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : Nat, ∀ s t W,
      FileCall.Returns D d (Fields.word s.exactQuery.input)
        (Fields.word (mask (s.exactQuery.n+1) (zeroCount s.exactQuery))) t W →
      let src := retainedBody s.req.rawCNF (basis s) s.req.acceptedWord
      let P := C*(src.length+1)^e
      ∃ u ≤ P+1+t, FileCall.Returns Z o (Fields.word src)
        (Fields.word (mask (s.exactQuery.n+1) (zeroCount s.exactQuery))) u (max P W) :=
  final_N_returns k basis basisParameter D d (fun s=>s.exactQuery.n+1)
    (fun s=>zeroCount s.exactQuery)

#print axioms zeroCount_fits
#print axioms final_exact_count_returns

end SharpETH.GeneralSender.ClauseBank
