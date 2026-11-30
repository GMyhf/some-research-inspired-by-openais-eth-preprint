import Paper7.GlobalParitySecondLinkPrinter
import Paper7.GlobalParitySecondTargets
import Paper7.GlobalParityVisitPositions

/-! Every original occupied occurrence gets its actual new numerical
name. Real measured cyclic links are added only for fibres containing
at least two positions. The old signed body is retained verbatim. -/
noncomputable section
namespace Paper7.GlobalParitySecondCloneFile
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityClauseBlocks GlobalParityClauseIndex GlobalParityCloneLinkPrinter GlobalParitySecondLinkPrinter
open GlobalParityFlattenPositions GlobalParitySecondTargets
open DefinitionalCNF CNFCloning PermissionDiagonalOrder GlobalParityChronologicalRanks GlobalParityChronologicalNames
open scoped Classical
def occurrence (P:Blocks Item k) (h:Term k) (x:Item k):Blocks Cl k:=
  .measured (GlobalParityFibreCounter.count P x.2.1 x.1)
    (piece (relocated P) h.up x.2.1.up ((idx _).plus (.constant 1)) x.1.up)
def copies (P:Blocks Item k) (h:Term k):Blocks Cl k:=GlobalParityScopedBlocks.splice
  (fun r x=>occurrence (GlobalParityScopedBlocks.forward move P r) (h.rename r) x) P id
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V) (ids:V→ℕ) (inject:Function.Injective ids) (m:ℕ→Bool)
omit [Fintype V] in
include inject in
theorem copied (P:Blocks Item k) (v:Fin k→ℕ) (data:P.denote (value_ m) v=List.ofFn (atom F ids))
    (h:Term k) (H:h.eval v=total F):
    (copies P h).denote (clauseValue m) v=(List.ofFn (occ F)).flatten:=by
  apply GlobalParityVisitPositions.checked F ids m P v data
  intro e r x w i en hit
  let R:=GlobalParityScopedBlocks.forward move P r;let u:=owner F ((numbering F).symm i)
  have same:R.denote (value_ m) w=List.ofFn (atom F ids):=by rw [GlobalParityScopedBlocks.exactMove (value_ m) move (GlobalParityClauseIndex.moved m),en];exact data
  have target:x.2.1.eval w=ids u:=congrArg (fun z:ℕ×(ℕ×Bool)=>z.2.1) hit
  have pos:x.1.eval w=i.val:=congrArg Prod.fst hit
  have high:(h.rename r).eval w=total F:=by rw [Term.renamed,en,H]
  have count_:((GlobalParityFibreCounter.count R x.2.1 x.1).text w).length=PermissionExposedCompactRank.rank (flag F u) i.val:=by
    rw [GlobalParityFibreRank.measured F ids inject m R w same _ _ u target (pos ▸ i.isLt.le),pos]
  let c:=PermissionExposedCompactRank.rank (flag F u) i.val;let z:=extend w c
  change (piece _ _ _ _ _).denote _ (extend w ((GlobalParityFibreCounter.count R x.2.1 x.1).text w).length)=_
  rw [count_]
  rw [written F ids inject m (relocated R) z ((lifted m R w c).trans same) _ _ _ _ u (by rw [Term.lifted,high]) (by rw [Term.lifted,target])]
  change (if 1<CNFCloning.count F u then [[(x.1.up.eval z,false),(PermissionBareVacancyRank.select_ _ _ (if (idx e).eval z+1<CNFCloning.count F u then (idx e).eval z+1 else 0),true)]] else [])=_
  have atpos:x.1.up.eval z=i.val:=(Term.lifted ..).trans pos
  have since:(idx e).eval z=c:=idx_val ..
  rw [atpos,since];rfl
def form (h:Term k) (p:Blocks Cl k):Blocks Cl k:=.append (GlobalParityClauseStamp.code (.constant 0) p) (copies (literalPositions p) h)
include inject in
theorem original (p:Blocks Cl k) (v:Fin k→ℕ) (h:Term k) (H:h.eval v=total F) (eq:p.denote (clauseValue m) v=rename ids F):
    (form h p).denote (clauseValue m) v=rename (fun x=>(secondIds F x).val)
      (GlobalParityOrderedOccurrence.formula F (secondOrder F) (signs F)):=by
  let P:=literalPositions p
  have data:P.denote (value_ m) v=List.ofFn (atom F ids):=by rw [GlobalParityClauseIndex.original,eq,table]
  rw [form,Blocks.denote,GlobalParityClauseStamp.full,eq,copied F ids inject m P v data h H]
  exact (congrArg₂ (·++·) (body_ F ids) (GlobalParitySecondTargets.source_ F)).symm.trans List.map_append.symm
#print axioms original
end Paper7.GlobalParitySecondCloneFile
end

