import Paper7.NativeDfsPolynomialBatch
import Paper7.OracleQueryBatch

/-! Submit every physically prepared question in order, including empty
questions and zero bits of the reply.  Legal-address input types describe
the correctness domain, while the ordinary and oracle machines are fixed. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open CircuitLanguages.Relativized CircuitLanguages.Relativized.Counter ReductionLanguages

def Relative {α:Type u} (A:Files.Word→Bool) (src out:α→Files.Word):Prop:=
  ∃q k:ℕ,∃M:Relativized.Machine q k,∃o:Fin k,∃B e:ℕ,∀x,
    ∃t≤B*((src x).length+1)^e,
      let S:=M.execute A 0 (M.initial (Fields.word (src x))) t
      M.command S=.halt ∧ S.head o=0 ∧
      ∀j h,S.tape o j h=RawWriter.sourceCell (Fields.word (out x)) j h

theorem batch {α:Type u} {src:α→Files.Word} {requests:α→List Files.Word}
    (prepared:Computes src (fun x=>Scratch.Map.records (requests x)))
    (A:Files.Word→Bool):Relative A src (fun x=>(requests x).map A):=by
  obtain ⟨D,o,B,e,run_⟩:=prepared
  let P:=fun n=>B*(n+1)^e
  have poly:PolyBound (fun n=>P n+5+4*(n+P n)):=by
    dsimp only [P]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,d,cost⟩:=poly
  refine ⟨_,_,Batch.machine D o,Batch.output D o,C,d,?_⟩
  intro x
  let qs:=requests x
  let n:=(src x).length
  obtain ⟨t,ht,ok⟩:=run_ x
  have L:(Scratch.Map.records qs).length≤n+P n:=(returned_length ok).trans (Nat.add_le_add_left ht _)
  obtain ⟨halt,pos,cells⟩:=QueryList.complete qs A
  obtain ⟨s,hs,done_,tapes⟩:=Handoff.captured D o QueryList.device A (Fields.word (src x))
    (Batch.source qs) t (1+QueryList.time qs) ok.1 ok.2.1 ok.2.2.1 halt
  have last_:=tapes (Fin.last (Counter.Streams.T 0))
  have loc:(Batch.raw D o).command ((Batch.raw D o).execute A 0 ((Batch.raw D o).initial (Fields.word (src x))) s)=.halt:=done_
  have head:((Batch.raw D o).execute A 0 ((Batch.raw D o).initial (Fields.word (src x))) s).head (Batch.output D o)=(qs.map A).length:=by
    rw [List.length_map];exact last_.1.trans pos
  have bytes:∀j h,((Batch.raw D o).execute A 0 ((Batch.raw D o).initial (Fields.word (src x))) s).tape (Batch.output D o) j h=
      RawWriter.sourceCell (Fields.word (qs.map A)) j h:=fun j h=>
    (congrArg (fun z=>z j h) last_.2).trans (cells j h)
  obtain ⟨u,hu,finished,zero,tape⟩:=OutputHome.rewound (Batch.raw D o) (Batch.output D o) A
    (Fields.word (src x)) s (qs.map A) loc head bytes
  have fees:=Batch.query_cost qs
  have limit:=cost n
  change P n+5+4*(n+P n)≤C*(n+1)^d at limit
  rw [List.length_map] at hu
  refine ⟨u,?_,finished,zero,?_⟩
  · change u≤C*(n+1)^d
    change t≤P n at ht
    omega
  · intro j h
    change _=RawWriter.sourceCell (Fields.word (qs.map A)) j h
    exact (congrArg (fun z=>z (Batch.output D o) j h) tape).trans (bytes j h)

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.batch
