import Paper7.GlobalParityOrderedPermissions

/-! The economical second clone keeps its immutable geometry across all
signs. Singleton fibres contribute no implication; empty fibres have no
copies. Both public enumerations can be chosen before any signs arrive. -/
noncomputable section
namespace Paper7.GlobalParityOrderedOccurrence
open DefinitionalCNF CNFCloning OrdinaryPermissions OccurrenceCycle FixedClause
open scoped Classical
variable {V:Type} [Fintype V] (S:CNF V)
structure Order where
  fiber:(v:V)→Fiber S v≃Fin (count S v)
  rows_:Copy S≃Fin (Fintype.card (Copy S))
def old:Order S:=⟨fun v=>Fintype.equivFin (Fiber S v),Fintype.equivFin _⟩
def name_ (o:Order S) (p:Position S):Copy S:=⟨owner S p,o.fiber (owner S p) ⟨p,rfl⟩⟩
def body (o:Order S) (s:Signs S):CNF (Copy S):=List.ofFn (fun i:Fin S.length=>
  List.ofFn (fun j:Fin S[i].length=>(name_ S o ⟨i,j⟩,s ⟨i,j⟩)))
def links (o:Order S):=GlobalParityOrderedPermissions.flatten_ o.rows_ (block S)
def formula (o:Order S) (s:Signs S):=body S o s++links S o
theorem source_order (s:Signs S):formula S (old S) s=graph S s:=rfl
theorem same_links (o:Order S) (x:Copy S→Bool):Holds (links S o) x ↔ Holds (implications S) x:=by
  rw [links,GlobalParityOrderedPermissions.blocks,implications,forall_blocks]
theorem restore (o:Order S) (s:Signs S) (x:V→Bool):
    Holds (body S o s) (fun c=>x c.1) ↔ Holds (repaint S s) x:=by
  have e:rename (fun c:Copy S=>c.1) (body S o s)=repaint S s:=by
    simp [body,repaint,rename,List.map_ofFn,Function.comp_def,name_]
  simpa only [e,Function.comp_def] using (holds_rename (fun c:Copy S=>c.1) (body S o s) x).symm
theorem pointwise (o:Order S) (s:Signs S) (y:Copy S→Bool):
    Holds (formula S o s) y ↔ Holds (graph S s) y:=by
  rw [formula,graph,holds_append,holds_append,same_links]
  by_cases h:Holds (implications S) y
  · let g:V→Bool:=fun v=>if hv:0<count S v then y ⟨v,⟨0,hv⟩⟩ else false
    have eq:y=(fun c:Copy S=>g c.1):=by
      funext c;change y c=(if hv:0<count S c.1 then _ else _)
      rw [dif_pos (Nat.zero_lt_of_lt c.2.isLt)];exact equal_fiber S y h c.1 c.2 _
    simp only [h,and_true];rw [eq,restore,local_holds]
  · simp only [h,and_false]
theorem immutable (o:Order S) (u v:Signs S):incidences (formula S o u)=incidences (formula S o v):=by
  simp [incidences,formula,body,List.map_ofFn,Function.comp_def]
#print axioms source_order
#print axioms pointwise
#print axioms immutable
end Paper7.GlobalParityOrderedOccurrence
end
