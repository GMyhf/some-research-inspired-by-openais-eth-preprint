import Paper7.NativeBooleanUniformWords

/-! A single polynomial-time ordinary compiler emits the complete
valid arithmetic description for each original input length. All
declarations precede quantification over the original input bits. -/

namespace Paper7.NativeBoolean.Tableau

open WordSimulation.MultiTape
open WordSimulation.MultiTape.UniformTableau
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def compiler (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1)
    (tape : Fin k) (track : Fin 2):=
  UnaryLoader.fromUnary (sourceCode (packageWriter M ctrl clock tape track)) digits .blank

def compilerInput (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1)
    (tape : Fin k) (track : Fin 2) (n : ℕ):=
  UnaryLoader.input (b:=6) (sourceCode (packageWriter M ctrl clock tape track))
    (rawValues (packageWriter M ctrl clock tape track).scratch (Fixed.values n))

theorem precision_size (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1)
    (tape : Fin k) (track : Fin 2) (n : ℕ) :
    let D:=description M ctrl clock tape track n
    D.precision≤D.body.length ∧ D.body.length≤D.write.length := by
  dsimp only
  constructor
  · change (outputWidth clock).eval (Fixed.values n)≤(complete _ _).length
    rw [complete_length]
    simp only [positions,List.length_map,List.length_range]
    omega
  · have h:=contains_ops (description M ctrl clock tape track n).body
    simp only [Description.write,List.length_append]
    omega

theorem uniform (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1)
    (tape : Fin k) (track : Fin 2) :
    ∃C d : ℕ,∀n,∃t,t≤C*(n+1)^d ∧
      let P:=packageWriter M ctrl clock tape track
      let D:=description M ctrl clock tape track n
      let out:=Fin.last (1+P.scratch)
      let S:=WordSimulation.MultiTape.run (compiler M ctrl clock tape track)
        (compilerInput M ctrl clock tape track n) t
      S.head out=(D.write.length:ℤ) ∧
      (∀z j,S.tape out z j.castSucc=digits (Streaming.sym .blank D.write z) j) ∧
      (compiler M ctrl clock tape track).table[WordSimulation.MultiTape.code (read S)]=none ∧
      readDescription D.write=some D ∧ Valid (18*(n+1)) D.body ∧
      D.precision≤D.body.length ∧ D.body.length≤D.write.length ∧ D.write.length≤t ∧
      NativePrograms.PrivateProgram (raw (I:=Fin n)) [] D.precision
        (fun x=>NativeBoolean.run D.body (NativeBoolean.initial (inputPorts n) x) 0) ∧
      ∀x : Fin n→Bool,
        (NativeBoolean.run D.body (NativeBoolean.initial (R:=FinitePrecision.Word D.precision) (inputPorts n) x) 0).val=
          FiniteThreshold.number (outputBits M ctrl clock (outputWidth clock) tape track n x) := by
  let P:=packageWriter M ctrl clock tape track
  obtain ⟨C,d,poly⟩:=uniform_cost P
  refine ⟨C,d,?_⟩
  intro n
  obtain ⟨t,ht,_,len,bytes,halt⟩:=ordinary P digits .blank blank_digits (Fixed.values n) n (fun _=>le_rfl)
  have printed : P.text (Fixed.values n)=(description M ctrl clock tape track n).write:=package_written M ctrl clock tape track n
  rw [printed] at len bytes
  have reached:=(reach (compiler M ctrl clock tape track) (compilerInput M ctrl clock tape track n)
    t (Fin.last (1+P.scratch))).2
  change (WordSimulation.MultiTape.run (compiler M ctrl clock tape track)
    (compilerInput M ctrl clock tape track n) t).head (Fin.last (1+P.scratch))=
      ((description M ctrl clock tape track n).write.length:ℤ) at len
  change (WordSimulation.MultiTape.run (compiler M ctrl clock tape track)
    (compilerInput M ctrl clock tape track n) t).head (Fin.last (1+P.scratch))≤0+(t:ℤ) at reached
  rw [len] at reached
  have size:=precision_size M ctrl clock tape track n
  exact ⟨t,ht.trans (poly n),len,bytes,halt,description_read _,description_valid M ctrl clock tape track n,
    size.1,size.2,by omega,word_private M ctrl clock (outputWidth clock) tape track n _,
    description_canonical M ctrl clock tape track n⟩

#print axioms uniform

end Paper7.NativeBoolean.Tableau
