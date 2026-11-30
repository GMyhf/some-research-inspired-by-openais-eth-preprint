import Paper7.GlobalParityFibreSelect

/-! Actual source-clone successor links. Counters first measure the
complete fibre. A live successor measures its global address, whereas
the final first-clone node closes directly on the declared root. -/
namespace Paper7.GlobalParityCloneLinkPrinter
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityClauseBlocks GlobalParityClauseIndex GlobalParityFibreCounter
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedCompactRank GlobalParityChronologicalRanks PermissionBareVacancyRank
def relocated (P:Blocks Item k):Blocks Item (k+1):=GlobalParityScopedBlocks.forward move P Fin.castSucc
theorem lifted (m:ℕ→Bool) (P:Blocks Item k) (v:Fin k→ℕ) (z:ℕ):
    (relocated P).denote (value_ m) (extend v z)=P.denote (value_ m) v:=by
  rw [relocated,GlobalParityScopedBlocks.exactMove (value_ m) move (GlobalParityClauseIndex.moved m)]
  exact congrArg (P.denote (value_ m)) (show extend v z∘Fin.castSucc=v from GlobalParityLocatedBlocks.drop_ id v z)
def link (x y:Term k):Blocks Cl k:=.one [fixed x false,fixed y true]
def finish (P:Blocks Item k) (h a j n x:Term k):Blocks Cl k:=
  .measured (GlobalParityFibreSelect.fee P h a j) (link x.up (n.up.plus (idx _)))
theorem finish_ (F:CNF V) [DecidableEq V] (ids:V→ℕ) (inject:Function.Injective ids) (m:ℕ→Bool)
    (P:Blocks Item k) (v:Fin k→ℕ) (data:P.denote (value_ m) v=List.ofFn (GlobalParityFlattenPositions.atom F ids))
    (h a j n x:Term k) (u:V) (size:h.eval v=total F) (name_:a.eval v=ids u) (valid:j.eval v<CNFCloning.count F u):
    (finish P h a j n x).denote (clauseValue m) v=[[(x.eval v,false),(n.eval v+select_ (flag F u) (total F) (j.eval v),true)]]:=by
  let z:=((GlobalParityFibreSelect.fee P h a j).text v).length
  have s:z=select_ (flag F u) (total F) (j.eval v):=GlobalParityFibreSelect.measured F ids inject m P v data h a j u size name_
    (valid.trans_eq (GlobalParityChronologicalRanks.count_ F u))
  change [[(x.up.eval (extend v z),false),(n.up.eval (extend v z)+(idx k).eval (extend v z),true)]]=_
  rw [Term.lifted,Term.lifted,idx_val,s]
def first (P:Blocks Item k) (h a j n x:Term k):Blocks Cl k:=.measured (GlobalParityFibreCounter.count P a h)
  (.test (j.up.plus (.constant 1)) (idx _) (finish (relocated P) h.up a.up j.up n.up x.up) (link x.up a.up))
theorem first_ (F:CNF V) [DecidableEq V] (ids:V→ℕ) (inject:Function.Injective ids) (m:ℕ→Bool)
    (P:Blocks Item k) (v:Fin k→ℕ) (data:P.denote (value_ m) v=List.ofFn (GlobalParityFlattenPositions.atom F ids))
    (h a j n x:Term k) (u:V) (size:h.eval v=total F) (name_:a.eval v=ids u):
    (first P h a j n x).denote (clauseValue m) v=[[(x.eval v,false),
      ((if j.eval v<CNFCloning.count F u then n.eval v+select_ (flag F u) (total F) (j.eval v) else ids u),true)]]:=by
  let c:=CNFCloning.count F u;let w:=extend v c
  have total_:((GlobalParityFibreCounter.count P a h).text v).length=c:=by
    rw [GlobalParityFibreRank.measured F ids inject m P v data a h u name_ size.le,size,←GlobalParityChronologicalRanks.count_]
  change (Blocks.test _ _ _ _).denote (clauseValue m) (extend v ((GlobalParityFibreCounter.count P a h).text v).length)=_
  rw [total_,Blocks.denote];change (if j.up.eval w+1≤(idx k).eval w then _ else _)=_
  rw [Term.lifted,idx_val];by_cases good:j.eval v<c
  · rw [if_pos (show j.eval v+1≤c from good),if_pos good,finish_ F ids inject m (relocated P) w ((lifted m P v c).trans data)
      h.up a.up j.up n.up x.up u (by rw [Term.lifted,size]) (by rw [Term.lifted,name_]) (by rw [Term.lifted];exact good),Term.lifted,Term.lifted,Term.lifted]
  · rw [if_neg (show ¬j.eval v+1≤c from good),if_neg good];change [[(x.up.eval w,false),(a.up.eval w,true)]]=_;rw [Term.lifted,Term.lifted,name_]
#print axioms first_
end Paper7.GlobalParityCloneLinkPrinter

