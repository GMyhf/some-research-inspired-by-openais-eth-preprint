import Paper7.DNNFExplicitTemplateRows

namespace Paper7.DNNF.Explicit.CounterBank.Template
open WordSimulation.MultiTape.CounterCode Stmt

def graphProgram (P : Printer) : Stmt Token 12 :=
  .seq (copyAdd 0 11 8) (.seq (.dec 11) (.seq (copyAdd 0 3 8) (outerProgram P)))

theorem graph_run (P : Printer) (N : ℕ) (out : List Token) :
    ∃c,c≤2048*(N+1)^4 ∧ Does (graphProgram P) (startStore N out) c
      (bank ⟨N,N,0,0,0⟩ 0 0 0 (out++graphCode P N)) := by
  let S:=startStore N out
  let A:=S.set 11 N
  let B:=bank ⟨N,0,0,0,0⟩ 0 0 0 out
  let C:=bank ⟨N,0,0,N,0⟩ 0 0 0 out
  have first:Does (copyAdd 0 11 8) S (7*N+2) A:=by
    simpa [S,A,startStore] using copied S 0 11 8 (by decide) (by decide) (by decide) rfl
  have second:Does (.dec 11) A 1 B:=by
    convert Does.dec A 11 using 1
    ext j
    · fin_cases j <;> simp [A,B,S,startStore,bank,Store.set,update]
    · rfl
  have third:Does (copyAdd 0 3 8) B (7*N+2) C:=by
    convert copied B 0 3 8 (by decide) (by decide) (by decide) rfl using 1
    ext j
    · fin_cases j <;> simp [B,C,bank,Store.set,update]
    · rfl
  obtain ⟨c,bound,last⟩:=outer_run P N out
  refine ⟨7*N+2+(1+(7*N+2+c)),?_,Does.seq first (Does.seq second (Does.seq third last))⟩
  nlinarith [Nat.zero_le (N^2),Nat.zero_le (N^3),Nat.zero_le (N^4)]


theorem code_edges (P : Printer) (N : ℕ) :
    graphCode P N=(Printed.entries N).flatMap P.code := by
  have point (x y : ℕ) : Template.point P N x y=(Printed.atPoint N x y).flatMap P.code:=by
    unfold Template.point vertexCode guardedCode Gate.value pointCode Printed.atPoint
    simp only [Bool.false_eq_true,↓reduceIte]
    split_ifs <;> simp
  simp only [graphCode,Printed.entries,List.flatMap_assoc]
  apply congrArg (fun f=>(List.range N).flatMap f)
  funext x
  change (List.range N).flatMap (Template.point P N x)=_
  apply congrArg (fun f=>(List.range N).flatMap f)
  funext y
  exact point x y

#print axioms graph_run
#print axioms code_edges
end Paper7.DNNF.Explicit.CounterBank.Template
