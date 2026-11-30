import Paper7.NativeFamilyQueryPrinter

/-! A transparent proposition packages the already proved actual run.
Keeping the finite machine dimensions under this definition avoids
normalizing its large constant transition alphabet in applications. -/
namespace Paper7.WordSimulation.MultiTape.FamilyTableau
open CounterCode.Stmt.Emitter

def Produced (F : Family k) (params : Fin k→Term d) (n L T z : Term d) (v : Fin d→ℕ) (t : ℕ) : Prop:=
  let P:=writer F params n L T z
  let D:=description F params n L T z v
  let out:=Fin.last (d+P.scratch)
  let S:=MultiTape.run (compiler F params n L T z) (compilerInput F params n L T z v) t
  S.head out=(D.write.length:ℤ) ∧
  (∀a j,S.tape out a j.castSucc=NativeBoolean.digits (Streaming.sym .blank D.write a) j) ∧
  (compiler F params n L T z).table[code (read S)]=none ∧
  NativeBoolean.readDescription D.write=some D ∧ NativeBoolean.Valid (18*(D.inputs+1)) D.body ∧
  D.body.length≤D.write.length ∧ D.write.length≤t

theorem produced (F : Family k) (params : Fin k→Term d) (n L T z : Term d) :
    ∃C e : ℕ,∀(v : Fin d→ℕ) (N : ℕ),(∀i,v i≤N)→∃t,t≤C*(N+1)^e ∧ Produced F params n L T z v t :=
  generated F params n L T z

theorem produced_length (F : Family k) (params : Fin k→Term d) (n L T z : Term d) (v : Fin d→ℕ) (t : ℕ)
    (actual : Produced F params n L T z v t) : (description F params n L T z v).write.length≤t:=
  actual.2.2.2.2.2.2

#print axioms produced
end Paper7.WordSimulation.MultiTape.FamilyTableau
