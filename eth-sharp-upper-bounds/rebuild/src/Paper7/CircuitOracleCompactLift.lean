import Paper7.WordMultiTapeFormulaYield

namespace Paper7.CircuitLanguages.Relativized.FormulaFootprint
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree

def liftVars (f : Fin d→Fin e):Fin (d+1)→Fin (e+1):=Fin.lastCases (Fin.last e) (fun i=>(f i).castSucc)
def rename : {d : ℕ}→Formula d→(Fin d→Fin e)→Formula e
  | _,.bit a,f=>.bit (a.rename f)
  | _,.fixed b,_=>.fixed b
  | _,.op m a b,f=>.op m (rename a f) (rename b f)
  | _,.branch p q a b,f=>.branch (p.rename f) (q.rename f) (rename a f) (rename b f)
  | _,.any n b,f=>.any (n.rename f) (rename b (liftVars f))

theorem lifted_env (v : Fin e→ℕ) (f : Fin d→Fin e) (j : ℕ):extend v j∘liftVars f=extend (v∘f) j:=by
  funext i;cases i using Fin.lastCases <;>simp only [Function.comp_apply,liftVars,extend,Fin.lastCases_last,Fin.lastCases_castSucc]

theorem tree (F : Formula d) (f : Fin d→Fin e) (v : Fin e→ℕ):(rename F f).tree v=F.tree (v∘f):=by
  induction F generalizing e with
  | bit=>simp only [rename,Formula.tree,Term.renamed]
  | fixed=>rfl
  | op _ _ _ ih jh=>simp only [rename,Formula.tree,ih,jh]
  | branch _ _ _ _ ih jh=>simp only [rename,Formula.tree,Term.renamed,ih,jh]
  | any n b ih=>
    simp only [rename,Formula.tree,Term.renamed,ih,lifted_env]
def lifted (F : Formula d):Formula (d+1):=rename F Fin.castSucc
theorem lift_value (F : Formula d) (v : Fin d→ℕ) (j : ℕ) (m : ℤ→Bool):
    (lifted F).value (extend v j) m=F.value v m:=by
  simp only [lifted,Formula.value,tree]
  have eq:extend v j∘Fin.castSucc=v:=by funext i;simp [extend,Function.comp_apply]
  rw [eq]

end Paper7.CircuitLanguages.Relativized.FormulaFootprint
#print axioms Paper7.CircuitLanguages.Relativized.FormulaFootprint.lift_value


