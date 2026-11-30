import Paper7.NativeValueTotalRecords
import Paper7.NativeValueTotalFile
import Paper7.OracleQueryVerifier

/-! A real nonadaptive count-bit query plan and an ordinary predicate
on the complete answer yield one globally clocked relative verifier.
The true number of accepting witnesses is an ordinary relative #P
function, uniformly on all the promised original files. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages

private theorem completed {α:Type} (src:α→Files.Word) (calls:α→List Files.Word)
    (made:Computes src (fun a=>Scratch.Map.records (calls a))):
    ∃requests:Input→List Files.Word,∃D:Decider,∃o:Fin D.k,∃C e:ℕ,
      Preparation.PrintsWithin D o (fun x=>Batch.source (requests x)) (fun n=>C*(n+1)^e) ∧
      ∀a,requests (Fields.word (src a))=calls a++[[],[]]:=by
  obtain ⟨Z,z,f,P,q,clock,ok⟩:=Capped.totalize made
  let requests:=fun x:Input=>RecordCompletion.read_ [] (Fields.bits (f x))
  have first:Prints Fields.bits (fun x=>Fields.bits (f x)):=
    ⟨Z,z,f,P,q,clock,fun x=>by rw [Fields.word_bits,Fields.word_bits]⟩
  have pre:Prints Fields.bits (fun x=>Fields.bits (f x)++[false,false]):=first.append (constant Fields.bits [false,false])
  obtain ⟨D,o,g,C,e,run_,out⟩:=pre
  have global (x:Input):g x=Batch.source (requests x):=by
    have equal:=out x;rw [Fields.word_bits] at equal
    rw [equal];apply congrArg Fields.word
    exact (RecordCompletion.closes [] (Fields.bits (f x))).symm
  refine ⟨requests,D,o,C,e,?_,?_⟩
  · rw [←funext global];exact run_
  · intro a;change RecordCompletion.read_ [] (Fields.bits (f _))=_
    rw [ok,Fields.bits_word,RecordCompletion.actual]

theorem OneRound.verifier {α:Type} {A:Files.Word→Bool} {src response:α→Files.Word}
    {accept:α→Bool} (h:OneRound A src response) (suffix:Computes response (fun a=>[accept a])):
    ∃V:Complexity.Verifier A,∀a,Complexity.Accept A V.device (Fields.word (src a)) ↔ accept a=true:=by
  obtain ⟨calls,made,replies⟩:=h
  obtain ⟨requests,D,o,C,e,pre,actual⟩:=completed src calls made
  let P:=fun n=>C*(n+1)^e
  let B:=fun n=>n+P n
  have size (x:Input):(Scratch.Map.records (requests x)).length≤B x.1:=Decoder.size (pre x)
  have p:PolyBound P:=⟨C,e,fun _=>le_rfl⟩
  have b:PolyBound B:=PolyBound.add PolyBound.identity p
  have trim:=RecordCompletion.trim response (fun _=>A []) (fun _=>A [])
  obtain ⟨U,u⟩:=GlobalParityClockedVerifier.verifier (GlobalParityModulusMenu.printed (Capped.totalize (trim.computes.then_ suffix)))
  obtain ⟨V,accepts⟩:=Batch.verified D o A requests P B pre size p b U
  refine ⟨V,?_⟩;intro a
  have eq:Batch.answers A (requests (Fields.word (src a)))=Fields.word (response a++[A [],A []]):=by
    rw [Batch.answers,actual,List.map_append,replies];rfl
  rw [accepts,eq];exact u a

theorem OneRound.counted {α:Type} {A:Files.Word→Bool} (src:α→Input) (c d:ℕ)
    (response:(a:α)→(Fin (c*((src a).1+1)^d)→Bool)→Files.Word)
    (accept:(a:α)→(Fin (c*((src a).1+1)^d)→Bool)→Bool)
    (calls:OneRound A (fun z:Σa,(Fin (c*((src a).1+1)^d)→Bool)=>Fields.bits (ReductionLanguages.pair (src z.1) z.2))
      (fun z=>response z.1 z.2))
    (suffix:Computes (fun z:Σa,(Fin (c*((src a).1+1)^d)→Bool)=>response z.1 z.2) (fun z=>[accept z.1 z.2])):
    ∃f:Input→ℕ,Complexity.SharpP A f ∧ ∀a,f (src a)=Nat.card {y:Fin (c*((src a).1+1)^d)→Bool//accept a y=true}:=by
  obtain ⟨V,all_⟩:=calls.verifier suffix
  refine ⟨Complexity.paths V c d,⟨V,c,d,fun _=>rfl⟩,?_⟩;intro a
  apply Nat.card_congr;apply Equiv.subtypeEquivRight;intro y
  simpa only [Fields.word_bits] using all_ ⟨a,y⟩

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.OneRound.verifier
#print axioms Paper7.NativeValueOracle.OneRound.counted
