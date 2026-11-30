import ClauseInitAlignment
import PhysicalGreedySemantic
import ClauseBasisFamily
import ClauseTannerBasisAxis

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.PhysicalGreedy.Rounds
open ETHSharpOuter.BinaryCode ETHSharpOuter.BinaryGreedyRank ETHSharpOuter.BinaryTanner ETHSharpOuter.Greedy
open SharpETH.Compact.NativeIncidenceEnvelope (Query)
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

open Classical in
theorem rankedResidual_sub {X : Type*} {m p : Nat} (h : 0<(2*m)^p)
    (vs : X→Fin m→Bool) (sat : Nat) (init : Finset X) (j : Nat) :
    rankedResidual h vs sat init j ⊆ init := by
  induction j with
  | zero => exact fun _ hx=>hx
  | succ j ih =>
    change rankedNext h vs sat (rankedResidual h vs sat init j) ⊆ init
    exact (Finset.filter_subset _ _).trans ih

open Classical in
theorem native_score_le_total {R : Type*} {k p : Nat}
    (s : BankContext k) (Q : R→BooleanRow s) (h : 0<(2*s.clauses.length)^p) (j i : Nat) :
    semanticScore h s.violated s.satCount (s.initiallyBad Q) j i ≤ 2^s.n := by
  let F := rankedResidual h s.violated s.satCount (s.initiallyBad Q) j
  let A := Finset.univ.filter (fun x : Finset (Fin s.n)=>s.violated x=zeroWord)
  have bad : F ⊆ s.initiallyBad Q := rankedResidual_sub h _ _ _ j
  have disj : Disjoint A F := by
    apply Finset.disjoint_left.mpr
    intro x a f
    have sa := (Finset.mem_filter.mp a).2
    have nsa := (Finset.mem_filter.mp (bad f)).2.1
    exact nsa sa
  have q : A.card+F.card≤2^s.n := by
    rw [←Finset.card_union_of_disjoint disj]
    simpa using (Finset.card_le_univ (A∪F))
  have bound : residualScore F s.violated (trialAt s.clauses.length p h i)≤F.card := by
    unfold residualScore
    calc
      _ ≤ ∑ _x ∈ F, (1 : Nat) := Finset.sum_le_sum (fun x _ => by split <;> simp)
      _ = F.card := by simp
  exact (Nat.add_le_add_left bound A.card).trans q

theorem first_rank_lt (score : Nat→Nat) (top j : Nat) (positive : 0<j) :
    (bestAfter score top j).1 < j := by
  induction j with
  | zero => omega
  | succ j ih =>
    change (if score j < (bestAfter score top j).2 then (j,score j)
      else bestAfter score top j).1 < j+1
    split
    · exact Nat.lt_succ_self j
    · cases j with
      | zero => simp [bestAfter]
      | succ j => exact (ih (Nat.succ_pos j)).trans (Nat.lt_succ_self _)

open Classical in
theorem original_menu_fit {R : Type*} {k p : Nat}
    (s : BankContext k) (Q : R→BooleanRow s) (h : 0<(2*s.clauses.length)^p)
    (j r : Nat) (mem : r∈mathematicalWinners h s.violated s.satCount (s.initiallyBad Q) j) :
    r < (2*s.clauses.length)^p := by
  induction j with
  | zero => simp [mathematicalWinners] at mem
  | succ j ih =>
    rw [mathematicalWinners,List.mem_cons] at mem
    rcases mem with rfl|tail
    · rw [←same_winner _ (2^s.n+1) _ h ((native_score_le_total s Q h j 0).trans_lt (Nat.lt_succ_self _))]
      exact first_rank_lt _ _ _ h
    · exact ih tail

#print axioms rankedResidual_sub
#print axioms native_score_le_total
#print axioms first_rank_lt
#print axioms original_menu_fit
end SharpETH.GeneralSender.ClauseBank

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.PhysicalGreedy.Rounds
open ETHSharpOuter.BinaryCode ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryTanner

/-- Only a typed proof view of the physically retained source and addressed
rank range; no plan is part of raw input or supplied to the controller. -/
structure GreedyPlan (k : Nat) where
  table : BankContext k
  nPos : 0<table.n
  B : Nat
  Bpos : 0<B
  digitFit : 2*table.clauses.length≤2^(table.w+1)
  limitFit : (2*table.clauses.length)^distanceDenom table.clauses.length B<2^(table.w+1)

def GreedyPlan.limit {k : Nat} (s : GreedyPlan k) :=
  (2*s.table.clauses.length)^distanceDenom s.table.clauses.length s.B

theorem GreedyPlan.limitPos {k : Nat} (s : GreedyPlan k) : 0<s.limit :=
  Nat.pow_pos (Nat.mul_pos (by decide) s.table.inhabitedBank)

def GreedyPlan.checks {k : Nat} (s : GreedyPlan k) :=
  positiveRows s.table.clauses.length s.B s.table.inhabitedBank s.Bpos

noncomputable def GreedyPlan.history {k : Nat} (s : GreedyPlan k) (j : Nat) :=
  mathematicalWinners s.limitPos s.table.violated s.table.satCount (s.table.initiallyBad s.checks) j

noncomputable def GreedyPlan.score {k : Nat} (s : GreedyPlan k) :=
  semanticScore s.limitPos s.table.violated s.table.satCount (s.table.initiallyBad s.checks)

theorem GreedyPlan.scoreFit {k : Nat} (s : GreedyPlan k) (j i : Nat) :
    s.score j i ≤ 2^s.table.n :=
  native_score_le_total s.table s.checks s.limitPos j i

theorem GreedyPlan.historyFit {k : Nat} (s : GreedyPlan k) (j i : Nat)
    (m : i∈s.history j) : i<s.limit :=
  original_menu_fit s.table s.checks s.limitPos j i m

noncomputable def GreedyPlan.measured {k : Nat} (s : GreedyPlan k) (j i : Nat) (iFit : i<s.limit) :
    MeasuredHistory k :=
  ⟨s.table,s.B,i,s.history j,s.digitFit,by
    intro r m
    apply lt_trans _ s.limitFit
    rcases List.mem_cons.mp m with e|h
    · simpa only [e] using iFit
    · exact s.historyFit j r h⟩

/-- Every state in the physical 3n schedule has a valid final packet.
Existence of the newest accepted word follows from n>0, not synthetic
advice or a padded candidate. -/
noncomputable def GreedyPlan.final {k : Nat} (s : GreedyPlan k) : FinalJob k :=
  let j := 3*s.table.n
  let stored := s.history j
  ⟨s.measured j 0 s.limitPos,stored.headD 0,stored.tail,rfl,by
    change stored=stored.headD 0::stored.tail
    have z : j≠0 := by have p:=s.nPos; omega
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero z
    have e : stored=s.history (u+1) := congrArg s.history hu
    rw [e]
    simp [GreedyPlan.history,mathematicalWinners]⟩

#print axioms GreedyPlan.scoreFit
#print axioms GreedyPlan.historyFit
#print axioms GreedyPlan.measured
#print axioms GreedyPlan.final
end SharpETH.GeneralSender.ClauseBank

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.PhysicalGreedy.Rounds
open ETHSharpOuter.BinaryCode ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryTanner
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)

noncomputable def GreedyPlan.source {k : Nat} (s : GreedyPlan k) :=
  SharpUpper.Canonical.source s.table.n (s.table.clauses.map (List.map Subtype.val))

noncomputable def GreedyPlan.top {k : Nat} (s : GreedyPlan k) := 2^s.table.n+1

theorem GreedyPlan.topFit {k : Nat} (s : GreedyPlan k) : s.top < 2^(s.table.n+1) := by
  unfold GreedyPlan.top
  rw [pow_succ]
  have h : 2≤2^s.table.n :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) s.nPos
  omega

theorem bounded_best_count (q : Nat→Nat) (top i : Nat) : (bestAfter q top i).2≤top := by
  induction i with
  | zero => exact le_rfl
  | succ i h =>
    change (if q i < (bestAfter q top i).2 then (i,q i) else bestAfter q top i).2 ≤ top
    split
    · rename_i e
      exact (Nat.le_of_lt e).trans h
    · exact h

def GreedyPlan.rowOrder {k : Nat} (s : GreedyPlan k) :=
  (basisAxis s.table.clauses.length s.B).symm

noncomputable def GreedyPlan.basisFrames {k : Nat} (s : GreedyPlan k) (x : MeasuredHistory k)
    (h : x.table=s.table) (b : x.B=s.B) : List (List x.table.Digit) :=
  selectedFrameData x (by rw [b];exact s.Bpos) (by
    rw [h,b]
    exact s.rowOrder)

noncomputable def GreedyPlan.cs {k : Nat} (s : GreedyPlan k) (j : Nat) : Frame :=
  let u := s.measured j 0 s.limitPos
  configured s.table.n (s.table.w+1) (s.table.n+1) s.limit s.top s.source
    (basisPayload u (s.basisFrames u rfl rfl)) s.score j

theorem GreedyPlan.acceptedBytes {k : Nat} (s : GreedyPlan k) (j i : Nat) (h : i<s.limit) :
    (s.cs j).accepted = (s.measured j i h).acceptedWord := by
  let m := s.measured j i h
  exact configured_accepted_identified m s.Bpos s.rowOrder s.limitPos j s.top rfl
    (fun u _=>(s.scoreFit u 0).trans_lt (Nat.lt_succ_self _))

structure ActiveGreedy (k : Nat) where
  s : GreedyPlan k
  j : Nat
  roundFit : j<3*s.table.n
  i : Nat
  live : i<s.limit

noncomputable def ActiveGreedy.request {k : Nat} (x : ActiveGreedy k) : MeasuredHistory k :=
  x.s.measured x.j x.i x.live

noncomputable def ActiveGreedy.frames {k : Nat} (x : ActiveGreedy k) :=
  x.s.basisFrames x.request rfl rfl

noncomputable def ActiveGreedy.frame {k : Nat} (x : ActiveGreedy k) : Frame :=
  x.s.cs x.j

noncomputable def ActiveGreedy.ask {k : Nat} (x : ActiveGreedy k) : Live := by
  let s := x.s
  let best := bestAfter (s.score x.j) s.top x.i
  have best_rank : best.1 < 2^(s.table.w+1) := by
    by_cases h : x.i=0
    · have z : best.1=0 := by simp [best,h,bestAfter]
      rw [z]
      exact Nat.two_pow_pos _
    · exact (first_rank_lt _ _ _ (Nat.pos_of_ne_zero h)).trans
        (x.live.trans s.limitFit)
  refine ⟨s.table.w+1,s.table.n+1,x.i,s.limit,best.1,best.2,s.score x.j x.i,
    x.frame.body,x.live,s.limitFit,best_rank,?_,?_⟩
  · exact (bounded_best_count _ _ _).trans_lt s.topFit
  · exact (s.scoreFit x.j x.i).trans_lt ((Nat.lt_succ_self _).trans s.topFit)

theorem ActiveGreedy.request_eq {k : Nat} (x : ActiveGreedy k) :
    x.ask.bank.request =
    (render (x.s.table.w+1) (x.s.table.n+1) x.s.limit x.frame.body
      (x.s.score x.j) x.s.top x.i).request := rfl

theorem ActiveGreedy.response_eq {k : Nat} (x : ActiveGreedy k) :
    x.ask.response=mask (x.s.table.n+1) (zeroCount (withBasisScore x.request x.frames)) := by
  have q := actual_ranked_count_identified x.request x.s.Bpos x.s.rowOrder x.s.limitPos x.j rfl
    (by
      intro i h
      rcases List.mem_cons.mp h with e|t
      · simpa only [e] using x.live
      · exact x.s.historyFit x.j i t)
  unfold Live.response
  exact congrArg (mask (x.s.table.n+1)) q.symm

/-- A dense ordinary callback on the true sender query becomes the exact
live scorer for the literal greedy controller. Every timed FileCall here
preserves the actual retained chosen rows and exact candidate index. -/
theorem attach_measured_greedy_score {k : Nat} (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : Nat, ∀ x : ActiveGreedy k, ∀ t W : Nat,
      FileCall.Returns D d (Fields.word (withBasisScore x.request x.frames).input)
        (Fields.word (mask (x.s.table.n+1) (zeroCount (withBasisScore x.request x.frames)))) t W →
      let P := C*(x.ask.bank.request.length+1)^e
      ∃ u ≤ P+1+t, FileCall.Returns Z o (Fields.word x.ask.bank.request)
        (Fields.word (mask (x.s.table.n+1) (x.s.score x.j x.i))) u (max P W) := by
  obtain ⟨Z,o,C,e,run_⟩ := actual_scored_family_call ActiveGreedy.request ActiveGreedy.ask ActiveGreedy.frame
    ActiveGreedy.frames (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
    (fun x=>x.s.acceptedBytes x.j x.i x.live) D d
  refine ⟨Z,o,C,e,?_⟩
  intro x t W ok P
  apply run_ x t W
  rw [x.response_eq]
  exact ok

#print axioms ActiveGreedy.request_eq
#print axioms ActiveGreedy.response_eq
#print axioms attach_measured_greedy_score
end SharpETH.GeneralSender.ClauseBank

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.PhysicalGreedy.Rounds
open ETHSharpOuter.BinaryCode ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryTanner
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)

noncomputable def FinalJob.selectedRows {k : Nat} (s : FinalJob k) :
    List (List s.req.table.Digit) := by
  classical
  by_cases h : 0<s.req.B
  · exact selectedFrameData s.req h (basisAxis s.req.table.clauses.length s.req.B).symm
  · exact []

/-- The one output call receives actual retained rank/history and matrix
payload. Fuel is precisely empty on entry. -/
noncomputable def FinalJob.terminalFrame {k : Nat} (s : FinalJob k) : Frame :=
  ⟨[],mask (s.req.table.w+1) 0,mask (s.req.table.n+1) (2^s.req.table.n+1),
    mask (s.req.table.w+1) ((2*s.req.table.clauses.length)^s.req.packet.slots),
    s.req.rawCNF,basisPayload s.req s.selectedRows,s.req.acceptedWord⟩

theorem GreedyPlan.finalRows {k : Nat} (s : GreedyPlan k) :
    s.final.selectedRows=s.basisFrames s.final.req rfl rfl := by
  unfold FinalJob.selectedRows GreedyPlan.basisFrames
  rw [dif_pos (show 0<s.final.req.B from s.Bpos)]
  rfl

theorem GreedyPlan.finalFrame_eq {k : Nat} (s : GreedyPlan k) :
    s.final.terminalFrame=s.cs (3*s.table.n) := by
  have h := s.acceptedBytes (3*s.table.n) 0 s.limitPos
  unfold FinalJob.terminalFrame
  rw [s.finalRows]
  have bytes : s.final.req.acceptedWord = (s.cs (3*s.table.n)).accepted := h.symm
  rw [bytes]
  simp only [GreedyPlan.cs,configured,Nat.sub_self,tally,List.replicate_zero]
  rfl

theorem GreedyPlan.exactFinalValue {k : Nat} (s : GreedyPlan k) :
    zeroCount (withBasisFinal s.final s.final.selectedRows)=s.table.satCount := by
  rw [s.finalRows]
  apply actual_terminal_count_identified s.final s.Bpos s.rowOrder s.limitPos s.nPos rfl
  intro r h
  exact s.historyFit _ r h

/-- Install the same dense callback for the extra literal terminal N(A).
The result is the required bare count at the configured score width. -/
theorem attach_measured_greedy_final {k : Nat} (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : Nat, ∀ x : GreedyPlan k, ∀ t W : Nat,
      FileCall.Returns D d (Fields.word (withBasisFinal x.final x.final.selectedRows).input)
        (Fields.word (mask (x.table.n+1) (zeroCount (withBasisFinal x.final x.final.selectedRows)))) t W →
      let P := C*((x.cs (3*x.table.n)).encode.length+1)^e
      ∃ u ≤ P+1+t, FileCall.Returns Z o (Fields.word (x.cs (3*x.table.n)).encode)
        (Fields.word (mask (x.table.n+1) x.table.satCount)) u (max P W) := by
  obtain ⟨Z,o,C,e,run_⟩ := actual_final_basis_N_call FinalJob.terminalFrame FinalJob.selectedRows
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) D d
  refine ⟨Z,o,C,e,?_⟩
  intro x t W ok P
  simpa only [x.finalFrame_eq,x.exactFinalValue] using run_ x.final t W ok

#print axioms GreedyPlan.finalFrame_eq
#print axioms GreedyPlan.exactFinalValue
#print axioms attach_measured_greedy_final
end SharpETH.GeneralSender.ClauseBank


namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.PhysicalGreedy.Rounds
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open NativeDfsControl.Exchange.Controller

def activeAt {k : Nat} (s : GreedyPlan k) (j : Fin (3*s.table.n)) (i : Fin s.limit) : ActiveGreedy k :=
  ⟨s,j.val,j.isLt,i.val,i.isLt⟩

/-- Both actual native scorer and extra terminal N(A) use the same
installed dense callback D. A D execution at every true request is
explicit; this assertion does not supply that machine merely by counting
its output abstractly. -/
theorem actual_measured_greedy_from_dense {k : Nat} (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k,
      ∃ J f A a B b C c K h V e : Nat,
      ∀ (s : GreedyPlan k) (T W : Nat→Nat→Nat) (finishTw finishSw : Nat),
        (∀ j : Fin (3*s.table.n), ∀ i : Fin s.limit,
          let x := activeAt s j i
          ∃ t ≤ T j i, FileCall.Returns D d
            (Fields.word (withBasisScore x.request x.frames).input)
            (Fields.word (mask (s.table.n+1) (zeroCount (withBasisScore x.request x.frames)))) t (W j i)) →
        (∃ t ≤ finishTw, FileCall.Returns D d
          (Fields.word (withBasisFinal s.final s.final.selectedRows).input)
          (Fields.word (mask (s.table.n+1) (zeroCount (withBasisFinal s.final s.final.selectedRows)))) t finishSw) →
      let xs := s.cs
      let cw := s.table.n+1
      let rw := s.table.w+1
      let states := fun j=>(xs j).encode
      let bnk := fun j i=>render rw cw s.limit (xs j).body (s.score j) s.top i
      let q := fun j i=>J*((bnk j i).request.length+1)^f
      let p := fun j i=>A*((false::(bnk j i).encode).length+cw+1)^a
      let r := fun j=>B*((bnk j 0).encode.length+(bnk j s.limit).encode.length+1)^b
      let ticks := fun j=>r j + spent (fun i=>(bnk j i).encode) (fun i=>p j i+(q j i+1+T j i)) s.limit
      let rooms := fun j=>max (r j) (spaceAt (fun i=>(bnk j i).encode) (fun i=>p j i+max (q j i) (W j i)) s.limit)
      let frame_ := fun j=>C*((false::states j).length+(bnk j s.limit).encode.length+1)^c
      let boot := K*((states 0).length+(states (3*s.table.n)).length+1)^h
      let G := V*((states (3*s.table.n)).length+1)^e
      ∃ u ≤ boot + spent states (fun j=>frame_ j+ticks j) (3*s.table.n)+1+(G+1+finishTw),
        FileCall.Returns Z o (Fields.word (states 0)) (Fields.word (mask cw s.table.satCount)) u
          (max (max boot (spaceAt states (fun j=>frame_ j+rooms j) (3*s.table.n))) (max G finishSw)) := by
  obtain ⟨B_,b_,J,f,roundCall⟩ := attach_measured_greedy_score (k:=k) D d
  obtain ⟨H,o,A,a,B,b,C,c,K,h,loopCall⟩ := scored_rounds B_ b_
  obtain ⟨F,r_,V,e,finalCall⟩ := attach_measured_greedy_final (k:=k) D d
  refine ⟨call H o F,slot o r_,J,f,A,a,B,b,C,c,K,h,V,e,?_⟩
  intro s T W finishTw finishSw dense final xs cw rw states bnk q p r ticks rooms frame_ boot G
  have countFits : ∀ j<3*s.table.n, ∀ i<s.limit, s.score j i<2^cw := by
    intro j _ i _
    exact (s.scoreFit j i).trans_lt ((Nat.lt_succ_self _).trans s.topFit)
  let T' := fun j i=>q j i+1+T j i
  let W' := fun j i=>max (q j i) (W j i)
  classical
  have ready : ∀ j<3*s.table.n, ∀ i<s.limit,
      ∃ u≤T' j i, FileCall.Returns B_ b_ (Fields.word (bnk j i).request)
        (Fields.word (mask cw (s.score j i))) u (W' j i) := by
    intro j hj i hi
    let x := activeAt s ⟨j,hj⟩ ⟨i,hi⟩
    obtain ⟨t,ht,query⟩ := dense ⟨j,hj⟩ ⟨i,hi⟩
    obtain ⟨u,hu,stored⟩ := roundCall x t (W j i) query
    rw [x.request_eq] at stored hu
    change u ≤ q j i + 1 + t at hu
    exact ⟨u,hu.trans (Nat.add_le_add_left ht _),stored⟩
  let tt (j i : Nat) := if hj:j<3*s.table.n then if hi:i<s.limit
      then (ready j hj i hi).choose else 0 else 0
  have calls : ∀ j<3*s.table.n, ∀ i<s.limit,
      FileCall.Returns B_ b_ (Fields.word (bnk j i).request)
        (Fields.word (mask cw (s.score j i))) (tt j i) (W' j i) := by
    intro j hj i hi
    simpa only [tt,dif_pos hj,dif_pos hi] using (ready j hj i hi).choose_spec.2
  have timeMono : ∀ j<3*s.table.n, ∀ i<s.limit, tt j i≤T' j i := by
    intro j hj i hi
    simpa only [tt,dif_pos hj,dif_pos hi] using (ready j hj i hi).choose_spec.1
  obtain ⟨u,hu,mid⟩ := loopCall s.table.n rw cw s.limit s.top s.source
    (s.cs 0).basis s.score tt W' s.nPos s.limitPos s.limitFit s.topFit countFits calls
  have hum : u ≤ boot+spent states (fun j=>frame_ j+ticks j) (3*s.table.n) := by
    apply hu.trans
    apply Nat.add_le_add_left
    apply spent_mono
    intro j hj
    apply Nat.add_le_add_left
    apply Nat.add_le_add_left
    apply spent_mono
    intro i hi
    exact Nat.add_le_add_left (timeMono j hj i hi) _
  obtain ⟨v,hv,output⟩ := final
  obtain ⟨w,hw,done⟩ := finalCall s v finishSw output
  obtain ⟨elapsed,cost,res⟩ := FileCall.executed H o F r_ _ _ _ u w _ _ mid done
  change w ≤ G + 1 + v at hw
  exact ⟨elapsed,cost.trans (Nat.add_le_add (Nat.add_le_add_right hum 1)
    (hw.trans (Nat.add_le_add_left hv _))),res⟩

#print axioms actual_measured_greedy_from_dense
end SharpETH.GeneralSender.ClauseBank
