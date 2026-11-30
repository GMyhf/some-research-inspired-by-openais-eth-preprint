import ClauseBasisBank

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask size)
open ETHSharpOuter.PhysicalGreedy
open ETHSharpOuter.PhysicalGreedy.Rounds
open SharpETH.Compact.NativeIncidenceEnvelope (Query)

def basisPayload {k : Nat} (s : MeasuredHistory k) (bs : List (List s.table.Digit)) : Word :=
  pair (tally s.B) (serialInput s.table.rankWord bs)

def withBasisScore {k : Nat} (s : MeasuredHistory k) (bs : List (List s.table.Digit)) : Query :=
  queryJoin s.table.n (bs.map s.table.rowTerms)
    (s.packet.history.frames.map s.table.rowTerms)

def withBasisFinal {k : Nat} (s : FinalJob k) (bs : List (List s.req.table.Digit)) : Query :=
  queryJoin s.req.table.n (bs.map s.req.table.rowTerms) s.exactQuery.rows

private theorem tally_width {α : Type} {src : α → Word} (w r : α→Nat)
    (R : Prints src (fun x=>mask (w x) (r x))) :
    Prints src (fun x=>tally (w x)) := by
  apply (R.then_ (substitute (fun x=>mask (w x) (r x)) (fun _=>[true]))).congr
  intro x
  change (mask (w x) (r x)).flatMap (fun _=>[true]) = List.replicate (w x) true
  rw [←List.map_eq_flatMap,List.map_const',size]

theorem actual_ranked_basis_and_history {k : Nat}
    (live : MeasuredHistory k → Live) (f : MeasuredHistory k → Frame)
    (bs : (s : MeasuredHistory k) → List (List s.table.Digit))
    (body : ∀ s,(live s).body=(f s).body)
    (candidate : ∀ s,mask (live s).rankWidth (live s).rank=s.candidateWord)
    (cnf : ∀ s,(f s).cnf=s.rawCNF)
    (basis : ∀ s,(f s).basis=basisPayload s (bs s))
    (accepted : ∀ s,(f s).accepted=s.acceptedWord) :
    Computes (fun s=>(live s).bank.request) (fun s=>(withBasisScore s (bs s)).input) := by
  let src := fun s=>(live s).bank.request
  have abi : Prints src (fun s=>rankedPort s.candidateWord
      (mask (live s).rankWidth (live s).bound) s.rawCNF (basisPayload s (bs s)) s.acceptedWord) := by
    apply (copy src).congr
    intro s
    change pair (mask (live s).rankWidth (live s).rank)
      (pair (mask (live s).rankWidth (live s).bound) (live s).body) = _
    rw [body,candidate]
    simp only [Frame.body,cnf,basis,accepted]
  have bw := tally_width (fun s=>s.table.w+1) MeasuredHistory.candidate abi.first
  have left := request_basis_bank src MeasuredHistory.table bs bw abi.second.second.first
    abi.second.second.second.first.second
  have B : Prints (fun s=>(f s).basis) (fun s=>tally s.B) := by
    have Q := fst_ (fun s : MeasuredHistory k=>tally s.B)
      (fun s=>serialInput s.table.rankWord (bs s))
    rw [show (fun s=>(f s).basis) = (fun s=>basisPayload s (bs s)) from funext basis]
    exact Q
  have right := original_ranked_query k live f body candidate cnf accepted B
  exact join_actual_queries src (fun s=>s.table.n)
    (fun s=>(bs s).map s.table.rowTerms)
    (fun s=>s.packet.history.frames.map s.table.rowTerms) left right

theorem actual_final_basis_and_history {k : Nat} (f : FinalJob k → Frame)
    (bs : (s : FinalJob k) → List (List s.req.table.Digit))
    (cnf : ∀ s,(f s).cnf=s.req.rawCNF)
    (basis : ∀ s,(f s).basis=basisPayload s.req (bs s))
    (accepted : ∀ s,(f s).accepted=s.req.acceptedWord) :
    Computes (fun s=>(f s).encode) (fun s=>(withBasisFinal s (bs s)).input) := by
  let src := fun s=>(f s).encode
  have abi : Prints src (fun s=>retainedBody s.req.rawCNF
      (basisPayload s.req (bs s)) s.req.acceptedWord) := by
    apply (final_request.reindex f).congr
    intro s
    change (f s).body = _
    simp only [Frame.body,cnf,basis,accepted]
  have first : Prints src (fun s=>mask (s.req.table.w+1) s.firstRank) := by
    have g : Prints src (fun s=>pair (mask (s.req.table.w+1) s.firstRank)
        (SharpUpper.Canonical.serial (s.tail.map (mask (s.req.table.w+1))))) := by
      apply abi.second.second.congr
      intro s
      unfold MeasuredHistory.acceptedWord
      rw [s.order,List.map_cons,SharpETH.GeneralSender.Radix.History.serial_cons]
    exact g.first
  have bw := tally_width (fun s=>s.req.table.w+1) FinalJob.firstRank first
  have left := request_basis_bank src (fun s=>s.req.table) bs bw abi.first abi.second.first.second
  have B : Prints (fun s=>(f s).basis) (fun s=>tally s.req.B) := by
    have Q := fst_ (fun s : FinalJob k=>tally s.req.B)
      (fun s=>serialInput s.req.table.rankWord (bs s))
    rw [show (fun s=>(f s).basis) = (fun s=>basisPayload s.req (bs s)) from funext basis]
    exact Q
  have right := original_final_query k f cnf accepted B
  exact join_actual_queries src (fun s=>s.req.table.n)
    (fun s=>(bs s).map s.req.table.rowTerms) (fun s=>s.exactQuery.rows) left right

theorem actual_ranked_basis_call {k : Nat}
    (live : MeasuredHistory k → Live) (f : MeasuredHistory k → Frame)
    (bs : (s : MeasuredHistory k) → List (List s.table.Digit))
    (body : ∀ s,(live s).body=(f s).body)
    (candidate : ∀ s,mask (live s).rankWidth (live s).rank=s.candidateWord)
    (cnf : ∀ s,(f s).cnf=s.rawCNF)
    (basis : ∀ s,(f s).basis=basisPayload s (bs s))
    (accepted : ∀ s,(f s).accepted=s.acceptedWord)
    (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : Nat, ∀ s t W,
      FileCall.Returns D d (Fields.word (withBasisScore s (bs s)).input)
        (Fields.word (live s).response) t W →
      let P := C*((live s).bank.request.length+1)^e
      ∃ u ≤ P+1+t, FileCall.Returns Z o (Fields.word (live s).bank.request)
        (Fields.word (live s).response) u (max P W) :=
  attach_score_call (actual_ranked_basis_and_history live f bs body candidate cnf basis accepted)
    D d (fun s=>(live s).response)

theorem actual_final_basis_N_call {k : Nat} (f : FinalJob k → Frame)
    (bs : (s : FinalJob k) → List (List s.req.table.Digit))
    (cnf : ∀ s,(f s).cnf=s.req.rawCNF)
    (basis : ∀ s,(f s).basis=basisPayload s.req (bs s))
    (accepted : ∀ s,(f s).accepted=s.req.acceptedWord)
    (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : Nat, ∀ s t W,
      FileCall.Returns D d (Fields.word (withBasisFinal s (bs s)).input)
        (Fields.word (mask (s.req.table.n+1) (zeroCount (withBasisFinal s (bs s))))) t W →
      let P := C*((f s).encode.length+1)^e
      ∃ u ≤ P+1+t, FileCall.Returns Z o (Fields.word (f s).encode)
        (Fields.word (mask (s.req.table.n+1) (zeroCount (withBasisFinal s (bs s))))) u (max P W) :=
  attach_score_call (actual_final_basis_and_history f bs cnf basis accepted) D d
    (fun s=>mask (s.req.table.n+1) (zeroCount (withBasisFinal s (bs s))))

#print axioms actual_ranked_basis_call
#print axioms actual_final_basis_N_call
#print axioms actual_final_basis_and_history
#print axioms actual_ranked_basis_and_history
end SharpETH.GeneralSender.ClauseBank



