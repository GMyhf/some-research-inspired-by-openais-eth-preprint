import Paper7.PrecisionTransportCircuitFamily
import Paper7.PrecisionTransportArbitraryEvaluator
import Paper7.NativePublicNumberFiles
import Paper7.CircuitLanguageShortWitness
import Paper7.CircuitBlocksDeployedReversal

/-! Parse the real public binary instruction package and feed its
unmodified private literals through the complete ordinary arithmetic
interpreter, then expose the low physical data track in source order. -/
noncomputable section
namespace Paper7.NativeValueOracle.IntegerFiles
open NativeBoolean NativeDfsControl NativeDfsControl.Files NativeBinary WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints
variable (C:Template) (pub:Public C) {S:Addresses.Family} (correct:Gives C S)
abbrev sourceLength (a:S.Index):=(S.source a).length
abbrev original (a:S.Index):=Fields.word (S.source a)
abbrev width_ (a:S.Index):=C.width (sourceLength a)
include pub in
theorem width_file:Num S.source (fun a=>width_ C a):=
  (copy S.source).length_.then_ (pub.width.reindex sourceLength)
include pub correct in
theorem native_track (b:Fin 2):Prints S.source (fun a=>List.ofFn (AddressCircuit.track (width_ C a) (Fields.word (S.value a)) b)):=by
  let n:=@sourceLength S;let s:=S.source;let D:=fun a=>C.code b (n a)
  have code:Prints s (fun a=>Fields.bits (BinaryCode.query (D a))):=(copy s).length_.then_ ((pub.constructor b).reindex n)
  have count_:Num s (fun a=>(D a).write.length):=by
    have q:=NativePublicNumbers.quotient_from s (fun a=>(Fields.bits (BinaryCode.query (D a))).length) (fun _=>7)
      (fun _=>(by decide:0<7)) code.length_ (constant s (tally 7))
    apply q.congr;intro a;apply congrArg tally
    simp [Fields.bits,BinaryCode.query,BinaryCode.encode]
  let ps:=fun a=>CircuitMedia.arguments (D a)
  have fields (j:Fin 3):Num s (fun a=>ps a j):=by
    fin_cases j;exact count_;exact (copy s).length_;exact width_file C pub
  let private_:=fun (a:S.Index)=>(original a).2
  let payload:=fun a=>Fields.bits (ReductionLanguages.pair (BinaryCode.query (D a)) (private_ a))
  have pair_:Prints s payload:=by
    apply (code.both (copy s)).congr;intro a;unfold payload;rw [ShortWitness.original_pair]
    change Files.pair _ (s a)=Files.pair _ (Fields.bits (Fields.word (s a)))
    rw [Fields.bits_word]
  have file_:Prints s (fun a=>Fields.bits (CircuitMedia.input_ (D a) (private_ a))):=
    Files.frame s (by decide:3≤252) ps payload fields pair_
  obtain ⟨machine,o,f,A,e,clock,read_⟩:=CircuitMedia.arbitrary
  have raw:=file_.raw clock (fun a=>read_ (D a) (private_ a) (pub.valid b (n a)))
  apply (raw.then_ (CircuitBlocks.Boundary.Deployment.reverse_file.reindex _)).congr
  intro a
  exact CircuitInteger.printed (D a) (private_ a) _ ((correct a).2 b)
end Paper7.NativeValueOracle.IntegerFiles
#print axioms Paper7.NativeValueOracle.IntegerFiles.native_track
