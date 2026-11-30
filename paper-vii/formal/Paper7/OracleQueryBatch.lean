import Paper7.CircuitOracleThinCountQueries
import Paper7.CircuitOraclePhysicalCapture
import Paper7.OracleOutputHome

/-! A complete real batch of queries, including construction, submission,
erasure, answer emission and rewind. Every phase uses the identical A. -/
namespace Paper7.CircuitLanguages.Relativized.Batch
open ReductionLanguages Preparation Counter WordSimulation.MultiTape

def source (xs : List Word):Input:=Fields.word (Scratch.Map.records xs)
def answers (A : Word→Bool) (xs : List Word):Input:=Fields.word (xs.map A)
def raw (D : Decider) (out : Fin D.k):=Handoff.call D out QueryList.device
def output (D : Decider) (out : Fin D.k):=Preparation.slot out (Fin.last (Streams.T 0))
def machine (D : Decider) (out : Fin D.k):=OutputHome.machine (raw D out) (output D out)

theorem query_cost (xs : List Word):
    QueryList.time xs≤3*(Scratch.Map.records xs).length ∧
      xs.length≤(Scratch.Map.records xs).length:=by
  induction xs with
  | nil=>simp [QueryList.time,Scratch.Map.records]
  | cons x xs ih=>
    simp only [QueryList.time,List.map_cons,List.sum_cons,QueryList.visitFee,
      Scratch.Map.records,List.flatMap_cons,List.length_append,Scratch.Map.record,
      Scratch.Map.pairs_size,List.length_cons] at *
    omega

theorem emitted (D : Decider) (out : Fin D.k) (A : Word→Bool)
    (requests : Input→List Word) (P B : ℕ→ℕ)
    (prep : Preparation.PrintsWithin D out (fun x=>source (requests x)) P)
    (size : ∀x,(Scratch.Map.records (requests x)).length≤B x.1):
    ∀x,∃t≤P x.1+2+3*B x.1,
      let S:=(raw D out).execute A 0 ((raw D out).initial x) t
      (raw D out).command S=.halt ∧ S.head (output D out)=(requests x).length ∧
      ∀z b,S.tape (output D out) z b=RawWriter.sourceCell (answers A (requests x)) z b:=by
  intro x
  obtain ⟨n,hn,stop,head,cells⟩:=prep x
  obtain ⟨halt,position,bytes⟩:=QueryList.complete (requests x) A
  obtain ⟨t,ht,done_,view⟩:=Handoff.captured D out QueryList.device A x (source (requests x)) n
    (1+QueryList.time (requests x)) stop head cells halt
  have price:=(query_cost (requests x)).1
  have length_:=size x
  refine ⟨t,by omega,done_,(view (Fin.last (Streams.T 0))).1.trans position,?_⟩
  intro z b
  exact (congrArg (fun m=>m z b) (view (Fin.last (Streams.T 0))).2).trans (bytes z b)

theorem returned (D : Decider) (out : Fin D.k) (A : Word→Bool)
    (requests : Input→List Word) (P B : ℕ→ℕ)
    (prep : Preparation.PrintsWithin D out (fun x=>source (requests x)) P)
    (size : ∀x,(Scratch.Map.records (requests x)).length≤B x.1):
    OutputHome.PrintsWithin (machine D out) (output D out) A
      (fun x=>answers A (requests x)) (fun n=>P n+2+3*B n+B n+3):=by
  apply OutputHome.converts (raw D out) (output D out) A (fun x=>(requests x).map A)
    (fun n=>P n+2+3*B n) B
  · simpa only [List.length_map] using emitted D out A requests P B prep size
  · intro x;rw [List.length_map];exact (query_cost (requests x)).2.trans (size x)

theorem polynomial (D : Decider) (out : Fin D.k) (A : Word→Bool)
    (requests : Input→List Word) (P B : ℕ→ℕ)
    (prep : Preparation.PrintsWithin D out (fun x=>source (requests x)) P)
    (size : ∀x,(Scratch.Map.records (requests x)).length≤B x.1)
    (p : PolyBound P) (b : PolyBound B):
    ∃C e : ℕ,OutputHome.PrintsWithin (machine D out) (output D out) A
      (fun x=>answers A (requests x)) (fun n=>C*(n+1)^e):=by
  have poly : PolyBound (fun n=>P n+2+3*B n+B n+3):=by
    repeat' first | exact p | exact b | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul
  obtain ⟨C,e,bound⟩:=poly
  refine ⟨C,e,?_⟩;intro x
  obtain ⟨t,ht,halt,zero,cells⟩:=returned D out A requests P B prep size x
  exact ⟨t,ht.trans (bound x.1),halt,zero,cells⟩

#print axioms emitted
#print axioms polynomial
end Paper7.CircuitLanguages.Relativized.Batch
