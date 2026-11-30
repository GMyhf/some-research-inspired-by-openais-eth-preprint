import Paper7.NativeFamilyTableauDescription

/-! A genuine ordinary query-generation machine. Its polynomial counts
the full package, all public-reference arithmetic, every output symbol,
rewinds within subroutines, and the final halt. -/
namespace Paper7.WordSimulation.MultiTape.FamilyTableau
open CounterCode.Stmt.Emitter

def compiler (F : Family k) (params : Fin k→Term d) (n L T z : Term d):=
  UnaryLoader.fromUnary (sourceCode (writer F params n L T z)) NativeBoolean.digits NativeBoolean.Symbol.blank
def compilerInput (F : Family k) (params : Fin k→Term d) (n L T z : Term d) (v : Fin d→ℕ):=
  UnaryLoader.input (b:=6) (sourceCode (writer F params n L T z)) (rawValues (writer F params n L T z).scratch v)

theorem generated (F : Family k) (params : Fin k→Term d) (n L T z : Term d) :
    ∃C e : ℕ,∀(v : Fin d→ℕ) (N : ℕ),(∀i,v i≤N)→
      ∃t,t≤C*(N+1)^e ∧
      let P:=writer F params n L T z
      let D:=description F params n L T z v
      let out:=Fin.last (d+P.scratch)
      let S:=MultiTape.run (compiler F params n L T z) (compilerInput F params n L T z v) t
      S.head out=(D.write.length:ℤ) ∧
      (∀a j,S.tape out a j.castSucc=NativeBoolean.digits (Streaming.sym .blank D.write a) j) ∧
      (compiler F params n L T z).table[code (read S)]=none ∧
      NativeBoolean.readDescription D.write=some D ∧ NativeBoolean.Valid (18*(D.inputs+1)) D.body ∧
      D.body.length≤D.write.length ∧ D.write.length≤t := by
  let P:=writer F params n L T z
  obtain ⟨C,e,poly⟩:=uniform_cost P
  refine ⟨C,e,?_⟩
  intro v N bound
  obtain ⟨t,ht,_,len,bytes,halt⟩:=ordinary P NativeBoolean.digits .blank NativeBoolean.blank_digits v N bound
  rw [written] at len bytes
  have reached:=(reach (compiler F params n L T z) (compilerInput F params n L T z v)
    t (Fin.last (d+P.scratch))).2
  change (MultiTape.run (compiler F params n L T z) (compilerInput F params n L T z v) t).head
    (Fin.last (d+P.scratch))=((description F params n L T z v).write.length:ℤ) at len
  change (MultiTape.run (compiler F params n L T z) (compilerInput F params n L T z v) t).head
    (Fin.last (d+P.scratch))≤0+(t:ℤ) at reached
  rw [len] at reached
  have size : (description F params n L T z v).body.length≤(description F params n L T z v).write.length:=by
    have h:=NativeBoolean.contains_ops (description F params n L T z v).body
    simp only [NativeBoolean.Description.write,List.length_append]
    omega
  exact ⟨t,ht.trans (poly N),len,bytes,halt,NativeBoolean.description_read _,description_valid F params n L T z v,size,by omega⟩

#print axioms generated
end Paper7.WordSimulation.MultiTape.FamilyTableau
