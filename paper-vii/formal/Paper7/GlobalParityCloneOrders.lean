import Paper7.GlobalParityOriginalPermissionFile

/-! The first occurrence clone permits explicit published fibre and row
orders. Every assignment has the same predicate in all of these orders.
The earlier source is the literal specialization to its two finite orders. -/
noncomputable section
namespace Paper7.GlobalParityCloneOrders
open DefinitionalCNF CNFCloning
open scoped Classical
variable {V:Type} [Fintype V] (F:CNF V)
structure Order where
  fiber:(v:V)→Fiber F v≃Fin (count F v)
  rows_:Clone F≃Fin (Fintype.card (Clone F))
def old:Order F:=⟨fun v=>Fintype.equivFin (Fiber F v),Fintype.equivFin _⟩
def at_ (o:Order F) (p:Position F):Clone F:=⟨owner F p,(o.fiber (owner F p) ⟨p,rfl⟩).succ⟩
def body (o:Order F):CNF (Clone F):=List.ofFn (fun c:Fin F.length=>
  List.ofFn (fun j:Fin F[c].length=>(at_ F o ⟨c,j⟩,F[c][j].2)))
def implications (o:Order F):CNF (Clone F):=List.ofFn (fun k:Fin (Fintype.card (Clone F))=>
  let c:=o.rows_.symm k;[(c,false),(next F c,true)])
def formula (o:Order F):=body F o++implications F o
theorem source_order:formula F (old F)=encode F:=rfl
theorem same_rows (o:Order F) (C:Clause (Clone F)):C∈implications F o ↔ C∈cycle F:=by
  constructor
  · intro hc;obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hc
    refine List.mem_ofFn.mpr ⟨Fintype.equivFin _ (o.rows_.symm k),?_⟩;simp
  · intro hc;obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hc
    refine List.mem_ofFn.mpr ⟨o.rows_ ((Fintype.equivFin _).symm k),?_⟩;simp
theorem same_links (o:Order F) (y:Clone F→Bool):Holds (implications F o) y ↔ Holds (cycle F) y:=by
  constructor
  · intro h c hc;exact h c ((same_rows F o c).mpr hc)
  · intro h c hc;exact h c ((same_rows F o c).mp hc)
theorem erase (o:Order F):rename (fun c:Clone F=>c.1) (body F o)=F:=by
  simp [rename,body,List.map_ofFn,at_,owner,Function.comp_def]
theorem retained (o:Order F) (x:V→Bool):Holds (body F o) (fun c=>x c.1) ↔ Holds F x:=by
  simpa only [erase,Function.comp_def] using (holds_rename (fun c:Clone F=>c.1) (body F o) x).symm
theorem pointwise (o:Order F) (y:Clone F→Bool):Holds (formula F o) y ↔ Holds (encode F) y:=by
  rw [formula,holds_append,same_links,encode_characterization]
  constructor
  · rintro ⟨hs,hc⟩
    have eq:=funext (cycle_constant F y hc)
    refine ⟨eq,(retained F o _).mp ?_⟩;rw [←eq];exact hs
  · rintro ⟨eq,hs⟩;rw [eq];exact ⟨(retained F o _).mpr hs,constant_cycle F (fun v=>y (root F v))⟩
theorem same_models (o:Order F):
    OrdinaryPermissions.model (formula F o)=OrdinaryPermissions.model (encode F):=by
  unfold OrdinaryPermissions.model
  exact congrArg Subtype (funext (fun y=>propext (pointwise F o y)))
#print axioms source_order
#print axioms pointwise
end Paper7.GlobalParityCloneOrders
end
