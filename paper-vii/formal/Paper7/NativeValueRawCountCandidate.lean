import Paper7.NativeValueRawCountParse
import Paper7.NativeValueWordCompare

/-! A real polynomial parser with a round-trip guard on arbitrary inputs.
It accepts the original count-bit grammar, even with a noncanonical
leading-zero index. The guard compares the entire occupied input. -/
noncomputable section
namespace Paper7.NativeValueOracle.RawCount
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages

structure Reader where
  parts:Files.Word→Parts
  fields_:Prints id (fun s=>(parts s).1)
  input_:Prints id (fun s=>(parts s).2)
  read_:∀p,parts (source p)=p
  valid:Prints id (fun s=>[decide (s=source (parts s))])

theorem total_component {α:Type} (s h:α→Files.Word) (reader:Prints s h):
    ∃f:Files.Word→Files.Word,Prints id f ∧ ∀a,f (s a)=h a:=by
  obtain ⟨D,o,F,K,d,exec,ok⟩:=reader
  let f:=fun w:Files.Word=>Fields.bits (F (Fields.word w))
  exact ⟨f,⟨D,o,F,K,d,exec,fun w=>(Fields.word_bits _).symm⟩,fun a=>by dsimp only [f];rw [ok,Fields.bits_word]⟩

theorem reader:Nonempty Reader:=by
  let body:=fun p:Parts=>Files.pair (Files.pair p.1 p.2) []
  have raw:Prints source body:=dropOne (fun _:Parts=>true) body
  have left:Prints source (fun p=>p.1):=raw.first.first
  have right:Prints source (fun p=>p.2):=raw.first.second
  obtain ⟨l,ls,lc⟩:=total_component source _ left
  obtain ⟨r,rs,rc⟩:=total_component source _ right
  let p:=fun s:Files.Word=>(l s,r s)
  have spell:Prints id (fun s=>source (p s)):=((ls.both rs).both (constant id [])).tag true
  have test:=((copy (id:Files.Word→Files.Word)).both spell).then_
    (WordCompare.equal.reindex (fun s:Files.Word=>(s,source (p s))))
  exact ⟨⟨p,ls,rs,fun a=>Prod.ext (lc a) (rc a),test⟩⟩

theorem correct (r:Reader) (s:Files.Word):CountBits.decode s=
    if s=source (r.parts s) then some (index_ (r.parts s),Fields.word (r.parts s).2) else none:=by
  split_ifs with valid
  · exact (congrArg CountBits.decode valid).trans (parsed _)
  · cases eq:CountBits.decode s with
    | none=>rfl
    | some t=>
      obtain ⟨p,h,_,_⟩:=successful eq
      exact (valid (by rw [h,r.read_])).elim

end Paper7.NativeValueOracle.RawCount
#print axioms Paper7.NativeValueOracle.RawCount.reader
#print axioms Paper7.NativeValueOracle.RawCount.correct
