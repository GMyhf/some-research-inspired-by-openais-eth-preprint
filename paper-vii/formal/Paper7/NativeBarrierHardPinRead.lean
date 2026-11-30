import Paper7.NativeBarrierHardPinPrinted
import Paper7.NativeBarrierHardPinRAM

namespace Paper7.NativeHardPins.Tables
open DefinitionalCNF CircuitEncoding
open scoped BigOperators Classical
variable {V:Type} {F:CNF V}

def spin (P:Sparse.Ports F) (values:V→Bool) (e:Sparse.Edge P×Bool):Bool:=values e.1.1

theorem copy_fixed (P:Sparse.Ports F) (v:V) (q:Fin (Comb.nodes (P.degree v))) (values:V→Bool):
    (original P (.inl ⟨v,q⟩)).lookup (spin P values)=true:=by
  rw [original,named,copied];change Sparse.equal P v q (fun e=>values e.val.1.1)
  exact (Sparse.variable_value P v q (fun e=>values e.1)).mpr (fun _ _ _ _=>rfl)

theorem clause_fixed (P:Sparse.Ports F) (c:Fin F.length) (values:V→Bool):
    (original P (.inr c)).lookup (spin P values)=clauseValue values F[c]:=by
  rw [original,named]
  have h:=signed (R:=ℤ) P c ((spin P values)∘Subtype.val)
  have old_:=CNFPortNetwork.clause_value (R:=ℤ) F c values
  change (if _ then (1:ℤ) else 0)=CNFPortNetwork.clauseTable F c (fun e=>values (CNFCloning.owner F e.val)) at h
  rw [old_] at h;split at h <;>split at h <;>simp_all

theorem all_fixed (P:Sparse.Ports F) (vs:List V) (values:V→Bool):
    (file P vs).all (fun t=>t.lookup (spin P values))=F.all (clauseValue values):=by
  have eq (e:Sparse.Edge P):(subdivide e).lookup (spin P values)=true:=by simp [subdivision_value,spin]
  apply Bool.eq_iff_iff.mpr;rw [List.all_eq_true,List.all_eq_true]
  constructor
  · intro all C mem
    obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp mem;let c:Fin F.length:=⟨i,hi⟩
    change clauseValue values F[c]=true
    rw [←clause_fixed P c values]
    exact all _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨c,rfl⟩)))
  · intro all r mem;rcases List.mem_append.mp mem with old_|added
    · rcases List.mem_append.mp old_ with cp|cl
      · obtain ⟨⟨v,q⟩,_,rfl⟩:=List.mem_map.mp cp;exact copy_fixed .. 
      · obtain ⟨c,rfl⟩:=List.mem_ofFn.mp cl;rw [clause_fixed];exact all _ (List.getElem_mem ..)
    · obtain ⟨e,_,rfl⟩:=List.mem_map.mp added;exact eq e

theorem source_read (c:Circuit (Fin w)) (ps:Pins w) (x:Fin w→Bool) (ok:Agrees ps x) (m:RAM.Bank) (allocated:∀i,m i.val=x i):
    let P:=Sparse.indexed (formula c ps)
    let state:=(RAM.execute w m (RAM.code c.table)).1
    (file P (wires w c.gates)).all (fun t=>t.lookup (spin P (state∘RAM.address)))=c.eval x:=by
  let state:=(RAM.execute w m (RAM.code c.table)).1
  have eval_:state∘RAM.address=env c.table x:=funext (RAM.bank c.table x m allocated)
  dsimp only;rw [all_fixed,show (RAM.execute w m (RAM.code c.table)).1∘RAM.address=env c.table x from eval_]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true]
  change Holds (formula c ps) (Sum.elim x (c.table.run (Op.value x))) ↔ c.eval x=true
  rw [holds];simp [ok]

theorem copy_slots (F:CNF (Wire (Fin w) g)) (P:Sparse.Ports F):
    (copiesList P (wires w g)).length=Fintype.card (Sparse.Copies P):=by
  change _=Fintype.card (Σv,Fin (Comb.nodes (P.degree v)))
  simp [copiesList,wires,List.length_flatMap,List.map_ofFn,List.sum_ofFn,Fintype.card_sigma,Fintype.sum_sum_type,Function.comp_def]

theorem edge_slots (F:CNF (Wire (Fin w) g)) (P:Sparse.Ports F):
    (edgesList P (wires w g)).length=Fintype.card (Sparse.Edge P):=by
  change _=Fintype.card (Σv,Fin (P.degree v) ⊕ Fin (P.degree v-3))
  simp [edgesList,wires,List.length_flatMap,List.map_ofFn,List.sum_ofFn,Fintype.card_sigma,Fintype.sum_sum_type,Function.comp_def]

theorem file_size (c:Circuit (Fin w)) (ps:Pins w):
    let P:=Sparse.indexed (formula c ps)
    (file P (wires w c.gates)).length≤40*records c:=by
  let F:=formula c ps;let P:=Sparse.indexed F;have h:=linear c ps
  change (file P (wires w c.gates)).length≤_
  simp only [file,List.length_append,List.length_map,List.length_ofFn,copy_slots,edge_slots]
  change F.length≤4*records c ∧ Sparse.size F≤12*records c ∧ Fintype.card (Sparse.Copies P)≤12*records c ∧ Fintype.card (Sparse.Edge P)≤24*records c at h
  omega

end Paper7.NativeHardPins.Tables
#print axioms Paper7.NativeHardPins.Tables.source_read
#print axioms Paper7.NativeHardPins.Tables.file_size

