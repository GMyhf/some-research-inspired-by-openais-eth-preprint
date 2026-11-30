import ClauseBasisLive

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask size)
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.PhysicalGreedy.Rounds

/-- Restrict the callback domain to actual live schedule states, rather
than requiring a live rank witness for arbitrary measured packets. -/
theorem actual_scored_family {α : Type} {k : Nat}
    (s : α→MeasuredHistory k) (live : α→Live) (f : α→Frame)
    (bs : (x : α)→List (List (s x).table.Digit))
    (body : ∀ x,(live x).body=(f x).body)
    (candidate : ∀ x,mask (live x).rankWidth (live x).rank=(s x).candidateWord)
    (cnf : ∀ x,(f x).cnf=(s x).rawCNF)
    (basis : ∀ x,(f x).basis=basisPayload (s x) (bs x))
    (accepted : ∀ x,(f x).accepted=(s x).acceptedWord) :
    Computes (fun x=>(live x).bank.request)
      (fun x=>(withBasisScore (s x) (bs x)).input) := by
  let src := fun x=>(live x).bank.request
  have abi : Prints src (fun x=>rankedPort (s x).candidateWord
      (mask (live x).rankWidth (live x).bound) (s x).rawCNF (basisPayload (s x) (bs x))
      (s x).acceptedWord) := by
    apply (copy src).congr
    intro x
    change pair (mask (live x).rankWidth (live x).rank)
      (pair (mask (live x).rankWidth (live x).bound) (live x).body) = _
    rw [body,candidate]
    simp only [Frame.body,cnf,basis,accepted]
  have bw : Prints src (fun x=>tally ((s x).table.w+1)) := by
    apply (abi.first.then_ (substitute (fun x=>(s x).candidateWord) (fun _=>[true]))).congr
    intro x
    change (mask ((s x).table.w+1) (s x).candidate).flatMap (fun _=>[true]) =
      List.replicate ((s x).table.w+1) true
    rw [←List.map_eq_flatMap,List.map_const',size]
  have retained := abi.second.second
  have left := request_basis_bank src (fun x=>(s x).table) bs bw
    retained.first retained.second.first.second
  have fargs : Prints src (fun x=>(s x).parameterInput) :=
    retained.second.first.first.both (retained.first.both (abi.first.both retained.second.second))
  have right := fargs.computes.then_ ((all_actual_history_query k).reindex s)
  exact join_actual_queries src (fun x=>(s x).table.n)
    (fun x=>(bs x).map (s x).table.rowTerms)
    (fun x=>(s x).packet.history.frames.map (s x).table.rowTerms) left right

theorem actual_scored_family_call {α : Type} {k : Nat}
    (s : α→MeasuredHistory k) (live : α→Live) (f : α→Frame)
    (bs : (x : α)→List (List (s x).table.Digit))
    (body : ∀ x,(live x).body=(f x).body)
    (candidate : ∀ x,mask (live x).rankWidth (live x).rank=(s x).candidateWord)
    (cnf : ∀ x,(f x).cnf=(s x).rawCNF)
    (basis : ∀ x,(f x).basis=basisPayload (s x) (bs x))
    (accepted : ∀ x,(f x).accepted=(s x).acceptedWord)
    (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : Nat, ∀ x t W,
      FileCall.Returns D d (Fields.word (withBasisScore (s x) (bs x)).input)
        (Fields.word (live x).response) t W →
      let P := C*((live x).bank.request.length+1)^e
      ∃ u ≤ P+1+t, FileCall.Returns Z o (Fields.word (live x).bank.request)
        (Fields.word (live x).response) u (max P W) :=
  attach_score_call (actual_scored_family s live f bs body candidate cnf basis accepted)
    D d (fun x=>(live x).response)

#print axioms actual_scored_family_call
#print axioms actual_scored_family
end SharpETH.GeneralSender.ClauseBank


