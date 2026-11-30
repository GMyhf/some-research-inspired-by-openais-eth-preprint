import Paper7.AlgebraPermissionFileLayout

/-! The annotated file computed on the very same original occurrence
positions; a permission tag occurs precisely once in the whole file. -/
namespace Paper7.PermissionFileTemplate
open DefinitionalCNF OrdinaryPermissions FixedClause HCPermissions PinOwners PermissionIndexedFile PermissionFileLayout
open scoped Classical BigOperators
noncomputable section
variable {V I:Type}[Fintype V][Fintype I]
def markRow (A:CNF (V⊕I))(c:Fin A.length):Row (Fintype.card (OccurrenceCycle.Copy A)) I:=
  List.ofFn (fun j:Fin (A.get c).length=>
    ((Fintype.equivFin _) (OccurrenceCycle.name A ⟨c,j⟩),
      (unary (A.get c)).elim (Sum.inl ((A.get c).get j).2) Sum.inr))
def fixedRow {n:ℕ}(r:Clause (Fin n)):Row n I:=r.map (fun z=>(z.1,Sum.inl z.2))
def rows (A:CNF (V⊕I)):List (Row (Fintype.card (OccurrenceCycle.Copy A)) I):=
  List.ofFn (markRow A)++(numbered (OccurrenceCycle.implications A)).map fixedRow

theorem evaluated (A:CNF (V⊕I))(f:I→Bool):
    (rows A).map (readRow f)=numbered (graph A (atPos A f)):=by
  simp only [rows,numbered,graph,sourceAt,rename,List.map_append,List.map_ofFn,List.map_map,Function.comp_def]
  congr 1
  · apply congrArg List.ofFn;funext c
    simp only [markRow,readRow,List.map_ofFn,Function.comp_def]
    apply congrArg List.ofFn;funext j
    change (_,val f ((unary (A.get c)).elim (.inl ((A.get c).get j).2) Sum.inr))=
      (_,shade f (A.get c) ((A.get c).get j))
    rw [shade_at f (A.get c) j]
    cases unary (A.get c) <;> rfl
  · apply List.map_congr_left;intro r _
    simp [fixedRow,readRow,List.map_map,val,Function.comp_def]

theorem file_values (A:CNF (V⊕I))(f:I→Bool):
    (program (rows A)).map (val f)=file (graph A (atPos A f)):=by rw [values,evaluated];rfl

theorem row_count (A:CNF (V⊕I))(c:Fin A.length)(i:I):
    (markRow A c).countP (fun z=>isOwner i z.2)=(decide (unary (A.get c)=some i)).toNat:=by
  rw [markRow,OccurrenceCycle.count_list]
  cases h:unary (A.get c) with
  | none=>simp [isOwner]
  | some j=>
    have same:((A.get c).length)=1:=unary_length _ _ h
    by_cases eq:j=i
    · subst j;simpa [isOwner] using same
    · simp [isOwner,eq]

omit [Fintype I] in
theorem fixed_empty {n:ℕ}(i:I)(r:Clause (Fin n)):
    (fixedRow r).countP (fun z=>isOwner i z.2)=0:=by
  apply List.countP_eq_zero.mpr;intro t mem;obtain ⟨b,_,rfl⟩:=List.mem_map.mp mem;simp [isOwner]
theorem unique (F:CNF V)(q:I→V)(w seed:I→Bool)(i:I):
    (program (rows (add F q w seed))).countP (isOwner i)=1:=by
  let A:=add F q w seed
  rw [PermissionFileLayout.count,rows,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_def,row_count,List.map_map]
  have zero:((numbered (OccurrenceCycle.implications A)).map
      (fun r=>(fixedRow r).countP (fun z=>isOwner i z.2))).sum=0:=by simp [fixed_empty]
  change (∑c:Fin A.length,(decide (unary (A.get c)=some i)).toNat)+_=1
  rw [zero,add_zero,MixedDraw.index_count A (fun c=>decide (unary c=some i))]
  exact unary_count F q w seed i

#print axioms file_values
#print axioms unique
end
end Paper7.PermissionFileTemplate
