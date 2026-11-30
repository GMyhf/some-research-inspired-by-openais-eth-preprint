import Paper7.AlgebraOccurrenceBounds

/-! A complete sign family is compiled on the same physical copy
vertices, the same cyclic implications and the same collection of
literal positions. A change of sign repaints just that position. -/

namespace Paper7.FixedClause

open DefinitionalCNF OrdinaryPermissions CNFCloning OccurrenceCycle
open scoped Classical BigOperators

variable {V:Type} [Fintype V] (S:CNF V)

abbrev Signs := Position S→Bool

def repaint (sgn:Signs S) : CNF V :=
  List.ofFn (fun i:Fin S.length=>List.ofFn (fun j:Fin S[i].length=>(owner S ⟨i,j⟩,sgn ⟨i,j⟩)))

omit [Fintype V] in
theorem repaint_mem (T:CNF V) (h:incidences S=incidences T) : ∃z:Signs S,repaint S z=T := by
  have hl:S.length=T.length:=by simpa [incidences] using congrArg List.length h
  let ci (i:Fin S.length):Fin T.length:=⟨i.val,hl ▸ i.isLt⟩
  have he (i:Fin S.length):S[i].map Prod.fst=T[ci i].map Prod.fst := by
    have hh:=List.getElem_of_eq h (i:=i.val) (by simp [incidences])
    simpa only [incidences,List.getElem_map] using hh
  have hc (i:Fin S.length): S[i].length=T[ci i].length:=by simpa using congrArg List.length (he i)
  let cj (i:Fin S.length) (j:Fin S[i].length):Fin T[ci i].length:=⟨j.val,j.isLt.trans_le (hc i).le⟩
  let z:Signs S:=fun p=>T[ci p.1][cj p.1 p.2].2
  refine ⟨z,List.ext_getElem (by simpa [repaint] using hl) ?_⟩
  intro i hi hi'
  let q:Fin S.length:=⟨i,by simpa [repaint] using hi⟩
  change (repaint S z)[q.val]=T[ci q]
  simp only [repaint,List.getElem_ofFn]
  apply List.ext_getElem
  · simpa using hc q
  · intro j hj hj'
    let w:Fin S[q].length:=⟨j,by simpa using hj⟩
    have hh:=List.getElem_of_eq (he q) (i:=j) (by simp only [List.length_map];exact w.isLt)
    simp only [List.getElem_map] at hh
    simp only [List.getElem_ofFn]
    exact Prod.ext hh rfl

noncomputable def sourceAt (sgn:Signs S) : CNF (Copy S) :=
  List.ofFn (fun i:Fin S.length=>List.ofFn (fun j:Fin S[i].length=>(name S ⟨i,j⟩,sgn ⟨i,j⟩)))

noncomputable def graph (sgn:Signs S) := sourceAt S sgn++implications S

theorem fixed (u v:Signs S) : incidences (graph S u)=incidences (graph S v) := by
  simp [incidences,graph,sourceAt,List.map_ofFn,Function.comp_def]

omit [Fintype V] in
theorem local_holds (sgn:Signs S) (x:V→Bool) :
    Holds (sourceAt S sgn) (fun c=>x c.1) ↔ Holds (repaint S sgn) x := by
  have h:rename (fun c:Copy S=>c.1) (sourceAt S sgn)=repaint S sgn:=by
    simp [rename,sourceAt,repaint,List.map_ofFn,Function.comp_def,owner_name]
  have h':=holds_rename (fun c:Copy S=>c.1) (sourceAt S sgn) x
  rw [h] at h';exact h'.symm

noncomputable def models (sgn:Signs S) (used:∀v,0<count S v) : model (graph S sgn) ≃ model (repaint S sgn) where
  toFun x:=
    let h:=(holds_append ..).mp x.property
    let g:V→Bool:=fun v=>x.val ⟨v,⟨0,used v⟩⟩
    have e:(fun c:Copy S=>g c.1)=x.val:=funext (fun c=>equal_fiber S x.val h.2 c.1 _ c.2)
    ⟨g,(local_holds S sgn g).mp (by rw [e];exact h.1)⟩
  invFun x:=⟨fun c=>x.val c.1,(holds_append ..).mpr ⟨(local_holds S sgn x.val).mpr x.property,all_same S _⟩⟩
  left_inv x:=by apply Subtype.ext;funext c;exact equal_fiber S x.val ((holds_append ..).mp x.property).2 c.1 _ c.2
  right_inv _:=rfl

theorem signed_width (sgn:Signs S) (w:ℕ) (hw:2≤w) (h:∀c∈S,c.length≤w) :
    ∀c∈graph S sgn,c.length≤w := by
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hc;exact (List.length_ofFn ..).le.trans (h _ (List.getElem_mem _))
  · exact width S w hw h c (List.mem_append_right _ hc)

theorem occurrence_same {A:Type} [DecidableEq A] {F G:CNF A} (h:incidences F=incidences G) (v:A) :
    occurrences F v=occurrences G v := by
  have eq:=congrArg List.flatten h
  simp only [incidences,←List.map_flatten] at eq
  have m:=congrArg (List.countP (fun x:A=>decide (x=v))) eq
  simpa [occurrences,List.countP_map,Function.comp_def] using m

theorem signed_degree (sgn:Signs S) (v:Copy S) : occurrences (graph S sgn) v≤3 := by
  have h:incidences (graph S sgn)=incidences (cloned S) := by
    change incidences (graph S sgn)=incidences (graph S (fun p=>S[p.1][p.2].2))
    exact fixed ..
  rw [occurrence_same h];exact degree_three .. 

theorem size_same {A:Type} {F G:CNF A} (h:incidences F=incidences G) : lengthSum F=lengthSum G := by
  have eq:=congrArg (fun l:List (List A)=>(l.map List.length).sum) h
  simpa [incidences,lengthSum,List.map_map,Function.comp_def] using eq

theorem size (sgn:Signs S) : lengthSum (graph S sgn)≤3*lengthSum S := by
  have h:incidences (graph S sgn)=incidences (cloned S) := by
    change incidences (graph S sgn)=incidences (graph S (fun p=>S[p.1][p.2].2))
    exact fixed ..
  exact (size_same h).le.trans (economical_size S)

#print axioms repaint_mem
#print axioms fixed
#print axioms models
#print axioms signed_width
#print axioms signed_degree
#print axioms size

end Paper7.FixedClause
