import Paper7.WordMultiTapeRawPairSearch
import Paper7.WordMultiTapeFlattenedConfig
import Paper7.NativeBooleanBinaryCandidate
import Paper7.CircuitLanguageFamilyFileTransducer

/-! A standard ordinary transducer returns the original source paired
with all chosen terminal RAM bits. A deterministic length search
constructs the exact initial configuration and no zero bit is omitted. -/
namespace Paper7.WordSimulation.MultiTape.RawPair
open CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem file (M : Machine q k B) (ctrl : Fin q→Bool) (source out : Fin k) (track : Fin B)
    (n T : Term d) (v : Fin d→ℕ) (put : Option X→Fin B→Bool) (xs : List X)
    (positive : 0<B) (blank : put none=fun _=>false) (length_ : n.eval v=B*xs.length):
    FamilyFile.result (program M ctrl source out track n T) (ScatteredPairFile.selection q k B n T) v
      (FlattenedInput.raw (fun x=>put (some x)) xs)=
      Fields.bits (ScatteredPairFile.result (n.eval v) (T.eval v)
        (FlattenedInput.raw (fun x=>put (some x)) xs)
        (fun z=>(run M (FlattenedInput.config ctrl source put xs) (T.eval v)).tape out z track)):=by
  let L:=ResidueSlices.index d
  let env_:=extend v xs.length
  let raw:=FlattenedInput.raw (fun x=>put (some x)) xs
  have bound:∀i h f,FlattenedInput.fields (B:=B) source L i h=some f→(f.values env_).valid (n.up.eval env_):=by
    apply FlattenedInput.bounded
    simpa only [L,env_,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last,Term.lifted] using length_.symm.le
  have config_:=FlattenedInput.gathered ctrl source put blank xs L env_
    (by simp only [L,env_,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last])
  have done_:=ScatteredPairFile.file M ctrl (FlattenedInput.fields source L) n.up T.up out track
    env_ raw raw bound (fun _ _=>rfl)
  rw [config_] at done_
  unfold FamilyFile.result
  rw [selected_rows M ctrl source out track n T v xs.length positive length_,←selection_lift q k B n T v xs.length]
  simpa only [FamilyFile.result,env_,Term.lifted] using done_

def family (M : Machine q k B) (ctrl : Fin q→Bool) (source out : Fin k) (track : Fin B)
    (C e : ℕ):Family 1:=program M ctrl source out track (.var 0) (NativeBoolean.BinaryVerifier.clock C e (.var 0))
def choose (q k B C e : ℕ):FamilyFile.Selection 1:=
  ScatteredPairFile.selection q k B (.var 0) (NativeBoolean.BinaryVerifier.clock C e (.var 0))

theorem original (M : Machine q k B) (ctrl : Fin q→Bool) (source out : Fin k) (track : Fin B)
    (C e : ℕ) (put : Option X→Fin B→Bool) (xs : List X)
    (positive : 0<B) (blank : put none=fun _=>false):
    FamilyFile.original (family M ctrl source out track C e) (choose q k B C e)
      (FlattenedInput.encode (fun x=>put (some x)) xs)=
      Fields.bits (pair (FlattenedInput.encode (fun x=>put (some x)) xs)
        (fun i : Fin (C*(xs.length*B+1)^e+1)=>(run M (FlattenedInput.config ctrl source put xs)
          (C*(xs.length*B+1)^e)).tape out i.val track)):=by
  let x:=FlattenedInput.encode (fun x=>put (some x)) xs
  let v:Fin 1→ℕ:=fun _=>x.1
  have done_:=file M ctrl source out track (.var 0) (NativeBoolean.BinaryVerifier.clock C e (.var 0)) v put xs
    positive blank (by change xs.length*B=B*xs.length;exact Nat.mul_comm _ _)
  have sourceBits:(⟨x.1,fun i=>FlattenedInput.raw (fun x=>put (some x)) xs i.val⟩:Input)=x:=by
    apply congrArg (fun f : Fin x.1→Bool=>(⟨x.1,f⟩:Input))
    funext i
    exact (NativeBinary.memory_at (Fields.bits x) ⟨i.val,by simp only [Fields.bits,List.length_ofFn];exact i.isLt⟩).trans
      (by simp only [Fields.bits,List.get_eq_getElem,List.getElem_ofFn];rfl)
  simp only [NativeBoolean.BinaryVerifier.clock_value,Term.eval,v] at done_
  unfold ScatteredPairFile.result at done_
  rw [sourceBits] at done_
  exact done_

#print axioms original
end Paper7.WordSimulation.MultiTape.RawPair
