import Paper7.GlobalParityFibreRank

/-! Recover the actual chronological location of the j-th occurrence.
For a valid rank j, exactly the positions before the answer have an
inclusive prefix count at most j. The machine physically counts those
positions rather than using an inverse-enumeration table as advice. -/
namespace Paper7.GlobalParityFibreSelect
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityClauseBlocks GlobalParityClauseIndex GlobalParityFibreCounter
open DefinitionalCNF PermissionDiagonalOrder PermissionExposedCompactRank GlobalParityChronologicalRanks
open PermissionBareVacancyRank
def fee (P:Blocks Item k) (h target needle:Term k):Printer Unit k:=forBound h
  (Counted.withLength (count (GlobalParityScopedBlocks.forward move P Fin.castSucc) target.up ((idx _).plus (.constant 1)))
    (ifLE (idx _) needle.up.up (letter ()) WordSimulation.MultiTape.CounterCode.Stmt.Emitter.empty))
theorem indicator (b:ℕ→Bool) (h j i:ℕ) (room:j<rank b h):
    rank b (i+1)≤j ↔ i<select_ b h j:=by
  obtain ⟨_,live,eq⟩:=selected b h j room
  constructor
  · intro le;by_contra no
    have q:select_ b h j ≤ i := by omega
    have increase:=mono b (Nat.succ_le_succ q)
    rw [step b (select_ b h j),live,eq] at increase
    change j+1 ≤ rank b (i+1) at increase
    exact (Nat.not_lt_of_ge le) increase
  · intro small;exact (mono b small).trans_eq eq
theorem units (s h:ℕ) (small:s≤h):((List.range h).flatMap (fun i=>if i<s then [()] else [])).length=s:=by
  induction h with
  | zero=>
    have eq:s=0:=by omega
    subst s;rfl
  | succ h ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append]
    by_cases tail:s≤h
    · rw [ih tail,if_neg (by omega)];rfl
    · have eq:s=h+1:=by omega
      have all:(List.range h).flatMap (fun i=>if i<s then [()] else [])=(List.range h).map (fun _=>()):=by
        rw [List.map_eq_flatMap];apply List.flatMap_congr;intro i hi;rw [if_pos (by have:=List.mem_range.mp hi;omega)]
      rw [all,List.length_map,List.length_range,if_pos (by omega)];exact eq.symm
theorem measured (F:CNF V) [DecidableEq V] (ids:V→ℕ) (inject:Function.Injective ids) (m:ℕ→Bool)
    (P:Blocks Item k) (v:Fin k→ℕ) (same:P.denote (value_ m) v=List.ofFn (GlobalParityFlattenPositions.atom F ids))
    (h target needle:Term k) (x:V) (size:h.eval v=total F) (vtarget:target.eval v=ids x) (room:needle.eval v<rank (flag F x) (total F)):
    ((fee P h target needle).text v).length=select_ (flag F x) (total F) (needle.eval v):=by
  let b:=flag F x;let j:=needle.eval v;let s:=select_ b (total F) j
  have en (i:ℕ):extend v i∘Fin.castSucc=v:=GlobalParityLocatedBlocks.drop_ id v i
  let R:=GlobalParityScopedBlocks.forward move P Fin.castSucc
  have data (i:ℕ):R.denote (value_ m) (extend v i)=List.ofFn (GlobalParityFlattenPositions.atom F ids):=by
    rw [GlobalParityScopedBlocks.exactMove (value_ m) move (moved m),en,same]
  have ranks (i:ℕ) (lt:i<total F):
      ((count R target.up ((idx _).plus (.constant 1))).text (extend v i)).length=rank b (i+1):=by
    have a:=GlobalParityFibreRank.measured F ids inject m R (extend v i) (data i) target.up ((idx _).plus (.constant 1)) x
      (by rw [Term.lifted,vtarget]) (by change (idx k).eval (extend v i)+1≤_;rw [idx_val];exact lt)
    simpa only [idx_val,Term.plus,Term.eval,Bin.eval] using a
  rw [fee,repeated,size]
  have sameUnits:(List.range (total F)).flatMap (fun i=>
      (Counted.withLength (count R target.up ((idx _).plus (.constant 1))) (ifLE (idx _) needle.up.up (letter ()) WordSimulation.MultiTape.CounterCode.Stmt.Emitter.empty)).text (extend v i))=
      (List.range (total F)).flatMap (fun i=>if i<s then [()] else []):=by
    apply List.flatMap_congr;intro i hi
    change (ifLE (idx (k+1)) needle.up.up (letter ()) WordSimulation.MultiTape.CounterCode.Stmt.Emitter.empty).text (extend (extend v i) ((count R target.up ((idx k).plus (.constant 1))).text (extend v i)).length)=_
    rw [le_test,idx_val,Term.lifted,Term.lifted,ranks i (List.mem_range.mp hi)]
    change (if rank b (i+1)≤j then [()] else [])=if i<s then [()] else []
    by_cases lt:i<s
    · rw [if_pos ((indicator b _ _ i room).mpr lt),if_pos lt]
    · rw [if_neg (fun h=>lt ((indicator b _ _ i room).mp h)),if_neg lt]
  rw [sameUnits,units s _ (selected b _ j room).1.le]
#print axioms measured
end Paper7.GlobalParityFibreSelect

