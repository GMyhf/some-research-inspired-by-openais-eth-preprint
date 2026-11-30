import Paper7.GlobalParityCloneLinkPrinter
import Paper7.GlobalParityFirstTargets
import Paper7.GlobalParityVisitPositions

/-! The printed first clone includes its original roots, even for
declared-but-unused inputs. Its remaining nodes are every actual
literal position. All implication targets use the measured fibre rank. -/
noncomputable section
namespace Paper7.GlobalParityFirstCloneFile
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityClauseBlocks GlobalParityClauseIndex GlobalParityCloneLinkPrinter
open GlobalParityFlattenPositions GlobalParityFirstTargets
open DefinitionalCNF CNFCloning PermissionDiagonalOrder GlobalParityChronologicalRanks
open GlobalParityChronologicalNames
open scoped Classical
def roots (P:Blocks Item k) (h n:Term k):Blocks Cl k:=.each n
  (first (relocated P) h.up (idx _) (.constant 0) n.up (idx _))
def occurrence (P:Blocks Item k) (h n:Term k) (x:Item k):Blocks Cl k:=
  .measured (GlobalParityFibreCounter.count P x.2.1 x.1)
    (first (relocated P) h.up x.2.1.up ((idx _).plus (.constant 1)) n.up (n.up.plus x.1.up))
def copies (P:Blocks Item k) (h n:Term k):Blocks Cl k:=GlobalParityScopedBlocks.splice
  (fun r x=>occurrence (GlobalParityScopedBlocks.forward move P r) (h.rename r) (n.rename r) x) P id
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V) (ids:V≃Fin t) (m:ℕ→Bool)
variable (P:Blocks Item k) (v:Fin k→ℕ) (data:P.denote (value_ m) v=List.ofFn (atom F (fun i=>(ids i).val)))
omit [Fintype V] in
include data in
theorem roots_ (h n:Term k) (H:h.eval v=total F) (N:n.eval v=t):
    (roots P h n).denote (clauseValue m) v=List.ofFn (old F ids):=by
  rw [roots,Blocks.denote,N,←List.map_coe_finRange,List.flatMap_map,List.ofFn_eq_map,List.map_eq_flatMap]
  apply List.flatMap_congr;intro j _
  let u:=ids.symm j;let w:=extend v j.val
  have a:(idx k).eval w=(ids u).val:=by rw [idx_val];change j.val=(ids (ids.symm j)).val;rw [Equiv.apply_symm_apply]
  rw [GlobalParityCloneLinkPrinter.first_ F (fun i=>(ids i).val) (Fin.val_injective.comp ids.injective) m (relocated P) w ((lifted m P v j.val).trans data) _ _ _ _ _ u
    (by rw [Term.lifted,H]) a,idx_val,Term.lifted,N]
  rfl
omit [Fintype V] in
include data in
theorem copied (h n:Term k) (H:h.eval v=total F) (N:n.eval v=t):
    (copies P h n).denote (clauseValue m) v=List.ofFn (occ F ids):=by
  let A:=fun i:V=>(ids i).val
  have inject:Function.Injective A:=Fin.val_injective.comp ids.injective
  have cf:(List.ofFn (fun i=>[occ F ids i])).flatten=List.ofFn (occ F ids):=by
    rw [List.ofFn_eq_map,List.ofFn_eq_map];change (List.finRange _).flatMap _=_;rw [DNNF.Explicit.PinnedFile.singletons]
  rw [←cf];apply GlobalParityVisitPositions.checked F A m P v data
  intro e r x w i en hit
  let R:=GlobalParityScopedBlocks.forward move P r;let u:=owner F ((numbering F).symm i)
  have same:R.denote (value_ m) w=List.ofFn (atom F A):=by rw [GlobalParityScopedBlocks.exactMove (value_ m) move (GlobalParityClauseIndex.moved m),en];exact data
  have target:x.2.1.eval w=A u:=congrArg (fun z:ℕ×(ℕ×Bool)=>z.2.1) hit
  have pos:x.1.eval w=i.val:=congrArg Prod.fst hit
  have high:(h.rename r).eval w=total F:=by rw [Term.renamed,en,H]
  have count_:((GlobalParityFibreCounter.count R x.2.1 x.1).text w).length=PermissionExposedCompactRank.rank (flag F u) i.val:=by
    rw [GlobalParityFibreRank.measured F A inject m R w same _ _ u target (pos ▸ i.isLt.le),pos]
  let c:=PermissionExposedCompactRank.rank (flag F u) i.val;let z:=extend w c
  change (GlobalParityCloneLinkPrinter.first _ _ _ _ _ _).denote _ (extend w ((GlobalParityFibreCounter.count R x.2.1 x.1).text w).length)=_
  rw [count_]
  rw [GlobalParityCloneLinkPrinter.first_ F A inject m (relocated R) z ((lifted m R w c).trans same) _ _ _ _ _ u (by rw [Term.lifted,high]) (by rw [Term.lifted,target])]
  change [[((n.rename r).up.eval z+x.1.up.eval z,false),
    ((if ((idx e).eval z+1)<CNFCloning.count F u then (n.rename r).up.eval z+_ else A u),true)]]=[occ F ids i]
  have num:(n.rename r).up.eval z=t:=by rw [Term.lifted,Term.renamed,en,N]
  have atpos:x.1.up.eval z=i.val:=(Term.lifted ..).trans pos
  have since:(idx e).eval z=c:=idx_val ..
  rw [num,atpos,since,show ((idx e).plus (.constant 1)).eval z=c+1 from congrArg (·+1) since];rfl
def form (n h:Term k) (p:Blocks Cl k):Blocks Cl k:=let P:=literalPositions p
  .append (GlobalParityClauseStamp.code n p) (.append (roots P h n) (copies P h n))
theorem original (p:Blocks Cl k) (n h:Term k) (N:n.eval v=t) (H:h.eval v=total F)
    (eq:p.denote (clauseValue m) v=rename (fun i=>(ids i).val) F):
    (form n h p).denote (clauseValue m) v=rename (fun x=>(first_ F ids x).val) (GlobalParityCloneOrders.formula F (firstOrder F ids)):=by
  let P:=literalPositions p
  have data:P.denote (value_ m) v=List.ofFn (atom F (fun i=>(ids i).val)):=by rw [GlobalParityClauseIndex.original,eq,table]
  rw [form,Blocks.denote,Blocks.denote,GlobalParityClauseStamp.full,eq,N,roots_ F ids m P v data h n H N,copied F ids m P v data h n H N]
  exact (congrArg₂ (·++·) (GlobalParityFirstTargets.body F ids) (GlobalParityFirstTargets.source_ F ids)).symm.trans List.map_append.symm
#print axioms original
end Paper7.GlobalParityFirstCloneFile
end

