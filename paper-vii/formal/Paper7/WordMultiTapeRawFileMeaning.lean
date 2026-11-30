import Paper7.WordMultiTapeRawFileSearch
import Paper7.WordMultiTapeFlattenedConfig
import Paper7.NativeBooleanBinaryCandidate
import Paper7.CircuitLanguageFamilyFileTransducer

/-! The bounded raw binary transducer reads its one original input and
returns every genuine nonblank terminal symbol through the actual port. -/
namespace Paper7.WordSimulation.MultiTape.RawFile
open CounterCode.Stmt.Emitter BooleanTree UniformTableau Interpreter
open CircuitLanguages.Preparation

theorem file (M : Machine q k B) (ctrl : Fin q→Bool) (source out : Fin k) (n T : Term d)
    (v : Fin d→ℕ) (put : Option X→Fin B→Bool) (xs : List X) (bits : ℕ→ℕ→Bool)
    (positive : 0<B) (blank : put none=fun _=>false) (length_ : n.eval v=B*xs.length)
    (meaning : ∀j≤T.eval v,∀h : Fin B,
      (run M (FlattenedInput.config ctrl source put xs) (T.eval v)).tape out j h=bits j h.val) :
    FamilyFile.result (program M ctrl source out n T) (ScatteredFile.selection q k B n T) v
      (FlattenedInput.raw (fun x=>put (some x)) xs)=
      (List.range (T.eval v+1)).flatMap (fun j=>if (List.finRange B).any (fun h=>bits j h.val)
        then (List.range B).map (bits j) else []):=by
  let L:=ResidueSlices.index d
  let env_:=extend v xs.length
  let raw:=FlattenedInput.raw (fun x=>put (some x)) xs
  have bound:∀i h f,FlattenedInput.fields (B:=B) source L i h=some f→(f.values env_).valid (n.up.eval env_):=by
    apply FlattenedInput.bounded
    simpa only [L,env_,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last,Term.lifted] using length_.symm.le
  have config_:=FlattenedInput.gathered ctrl source put blank xs L env_ (by simp only [L,env_,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last])
  have done_:=ScatteredFile.file M ctrl (FlattenedInput.fields source L) n.up T.up out env_ raw raw bits bound (fun _ _=>rfl)
    (by intro j hj h;rw [config_,Term.lifted];exact meaning j (by simpa only [env_,Term.lifted] using hj) h)
  unfold FamilyFile.result
  rw [selected_rows M ctrl source out n T v xs.length positive length_,←selection_lift q k B n T v xs.length]
  simpa only [FamilyFile.result,env_,Term.lifted] using done_

def family (M : Machine q k B) (ctrl : Fin q→Bool) (source out : Fin k) (C e : ℕ):Family 1:=
  program M ctrl source out (.var 0) (NativeBoolean.BinaryVerifier.clock C e (.var 0))
def choose (q k B C e : ℕ):FamilyFile.Selection 1:=
  ScatteredFile.selection q k B (.var 0) (NativeBoolean.BinaryVerifier.clock C e (.var 0))

theorem original (M : Machine q k B) (ctrl : Fin q→Bool) (source out : Fin k) (C e : ℕ)
    (put : Option X→Fin B→Bool) (xs : List X) (bits : ℕ→ℕ→Bool)
    (positive : 0<B) (blank : put none=fun _=>false)
    (meaning : ∀j≤C*(xs.length*B+1)^e,∀h : Fin B,
      (run M (FlattenedInput.config ctrl source put xs) (C*(xs.length*B+1)^e)).tape out j h=bits j h.val) :
    FamilyFile.original (family M ctrl source out C e) (choose q k B C e)
      (FlattenedInput.encode (fun x=>put (some x)) xs)=
      (List.range (C*(xs.length*B+1)^e+1)).flatMap (fun j=>if (List.finRange B).any (fun h=>bits j h.val)
        then (List.range B).map (bits j) else []):=by
  let v:Fin 1→ℕ:=fun _=>xs.length*B
  have done_:=file M ctrl source out (.var 0) (NativeBoolean.BinaryVerifier.clock C e (.var 0)) v put xs bits
    positive blank (by change xs.length*B=B*xs.length;exact Nat.mul_comm _ _)
    (by simpa only [NativeBoolean.BinaryVerifier.clock_value,Term.eval,v] using meaning)
  simpa only [FamilyFile.original,family,choose,NativeBoolean.BinaryVerifier.clock_value,Term.eval,v] using done_

#print axioms original
end Paper7.WordSimulation.MultiTape.RawFile
