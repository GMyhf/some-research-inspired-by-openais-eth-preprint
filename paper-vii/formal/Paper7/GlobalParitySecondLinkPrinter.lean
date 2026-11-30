import Paper7.GlobalParityCloneLinkPrinter

/-! Economical occurrence cycles omit empty and single-element fibres.
The last occurrence wraps to the actually measured first occurrence;
the other targets use the inclusive rank at the preceding site. -/
namespace Paper7.GlobalParitySecondLinkPrinter
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityClauseBlocks GlobalParityClauseIndex GlobalParityCloneLinkPrinter
open DefinitionalCNF CNFCloning PermissionDiagonalOrder GlobalParityChronologicalRanks PermissionBareVacancyRank
def piece (P:Blocks Item k) (h a j x:Term k):Blocks Cl k:=.measured (GlobalParityFibreCounter.count P a h)
  (.test (.constant 2) (idx _)
    (.test (j.up.plus (.constant 1)) (idx _)
      (finish (relocated P) h.up a.up j.up (.constant 0) x.up)
      (finish (relocated P) h.up a.up (.constant 0) (.constant 0) x.up)) .empty)
theorem written (F:CNF V) [DecidableEq V] (ids:V→ℕ) (inject:Function.Injective ids) (m:ℕ→Bool)
    (P:Blocks Item k) (v:Fin k→ℕ) (data:P.denote (value_ m) v=List.ofFn (GlobalParityFlattenPositions.atom F ids))
    (h a j x:Term k) (u:V) (size:h.eval v=total F) (name_:a.eval v=ids u):
    (piece P h a j x).denote (clauseValue m) v=
      if 1<CNFCloning.count F u then [[(x.eval v,false),
        (select_ (flag F u) (total F) (if j.eval v<CNFCloning.count F u then j.eval v else 0),true)]] else []:=by
  let c:=CNFCloning.count F u;let w:=extend v c
  have total_:((GlobalParityFibreCounter.count P a h).text v).length=c:=by
    rw [GlobalParityFibreRank.measured F ids inject m P v data a h u name_ size.le,size,←GlobalParityChronologicalRanks.count_]
  change (Blocks.test _ _ _ _).denote (clauseValue m) (extend v ((GlobalParityFibreCounter.count P a h).text v).length)=_
  rw [total_,Blocks.denote];change (if 2≤(idx k).eval w then _ else [])=_
  rw [idx_val];by_cases multi:1<c
  · rw [if_pos (show 2≤c from multi),if_pos multi,Blocks.denote]
    change (if j.up.eval w+1≤(idx k).eval w then _ else _)=_
    rw [Term.lifted,idx_val]
    have ok: (relocated P).denote (value_ m) w=List.ofFn (GlobalParityFlattenPositions.atom F ids):=(lifted m P v c).trans data
    have H:h.up.eval w=total F:=by rw [Term.lifted,size]
    have A:a.up.eval w=ids u:=by rw [Term.lifted,name_]
    by_cases good:j.eval v<c
    · rw [if_pos (show j.eval v+1≤c from good),if_pos good,finish_ F ids inject m _ w ok _ _ _ _ _ u H A (by rw [Term.lifted];exact good),Term.lifted,Term.lifted]
      simp only [Term.eval,Nat.zero_add]
    · rw [if_neg (show ¬j.eval v+1≤c from good),if_neg good,finish_ F ids inject m _ w ok h.up a.up (.constant 0) (.constant 0) x.up u H A (show 0<c by omega),Term.lifted]
      simp only [Term.eval,Nat.zero_add]
  · rw [if_neg (show ¬2≤c from multi),if_neg multi]
#print axioms written
end Paper7.GlobalParitySecondLinkPrinter

