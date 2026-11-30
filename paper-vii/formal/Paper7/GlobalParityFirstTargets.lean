import Paper7.GlobalParityIndexClones
import Paper7.GlobalParityClauseStamp

/-! Numerical target addresses of precisely the original first-clone
cycles. Declarations with no occurrences receive their genuine
self-loop. Every occupied declaration closes on its own root. -/
noncomputable section
namespace Paper7.GlobalParityFirstTargets
open DefinitionalCNF CNFCloning PermissionDiagonalOrder GlobalParityChronologicalRanks GlobalParityChronologicalNames
open GlobalParityIndexClones PermissionBareVacancyRank
open scoped Classical
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V) (ids:V≃Fin n)
def dest (v:V) (r:ℕ):ℕ:=if r<count F v then n+select_ (flag F v) (total F) r else (ids v).val
omit [Fintype V] in
theorem id_next (v:V) (a:Fin (count F v+1)):
    (first_ F ids (next F ⟨v,a⟩)).val=dest F ids v a.val:=by
  rw [first_next,firstName,dest]
  by_cases lt:a.val<count F v
  · rw [if_pos lt,Nat.mod_eq_of_lt (by omega),if_neg (by omega)];rfl
  · have eq:a.val=count F v:=by have:=a.isLt;omega
    rw [if_neg lt,eq,Nat.mod_self,if_pos rfl]
theorem body:
    rename (fun x=>(first_ F ids x).val) (GlobalParityCloneOrders.body F (firstOrder F ids))=
      GlobalParityClauseStamp.content n (rename (fun x=>(ids x).val) F):=by
  rw [GlobalParityClauseStamp.indexed]
  simp only [GlobalParityCloneOrders.body,rename,List.map_ofFn,Function.comp_def,occ_id]
def old (i:Fin n):Clause ℕ:=[(i.val,false),(dest F ids (ids.symm i) 0,true)]
def occ (i:Fin (total F)):Clause ℕ:=
  let v:=owner F ((numbering F).symm i)
  [(n+i.val,false),(dest F ids v (PermissionExposedCompactRank.rank (flag F v) i.val+1),true)]
def links:=List.ofFn (old F ids)++List.ofFn (occ F ids)
omit [Fintype V] in
theorem by_clone (c:Clone F):
    let f:=(fun x:Clone F=>(first_ F ids x).val)
    [(f c,false),(f (next F c),true)]=
      (read_ F c).elim (fun v=>old F ids (ids v)) (fun p=>occ F ids (numbering F p)):=by
  rcases c with ⟨v,j⟩;refine Fin.cases ?_ (fun a=>?_) j
  · change [((ids v).val,false),((first_ F ids (next F ⟨v,0⟩)).val,true)]=old F ids (ids v)
    rw [id_next,old,Equiv.symm_apply_apply];rfl
  · let p:=((order F v).symm a).val
    have own:owner F p=v:=((order F v).symm a).property
    have ranked:PermissionExposedCompactRank.rank (flag F v) (numbering F p).val=a.val:=by
      rw [←address F v ((order F v).symm a),Equiv.apply_symm_apply]
    have x:(first_ F ids ⟨v,a.succ⟩).val=n+(numbering F p).val:=rfl
    change [((first_ F ids ⟨v,a.succ⟩).val,false),((first_ F ids (next F ⟨v,a.succ⟩)).val,true)]=occ F ids (numbering F p)
    rw [x,id_next,occ,Equiv.symm_apply_apply,own,ranked];rfl
def atOrdinal (j:Fin (n+total F)):Clone F:=(first_ F ids).symm j
omit [Fintype V] in
theorem left (i:Fin n):atOrdinal F ids (Fin.castAdd (total F) i)=root F (ids.symm i):=by
  apply (first_ F ids).injective;rw [atOrdinal,Equiv.apply_symm_apply];apply Fin.ext
  rw [root_id,Equiv.apply_symm_apply];rfl
theorem right (i:Fin (total F)):atOrdinal F ids (Fin.natAdd n i)=GlobalParityCloneOrders.at_ F (firstOrder F ids) ((numbering F).symm i):=by
  apply (first_ F ids).injective;rw [atOrdinal,Equiv.apply_symm_apply];apply Fin.ext
  rw [occ_id,Equiv.apply_symm_apply];rfl
theorem source_:rename (fun x=>(first_ F ids x).val) (GlobalParityCloneOrders.implications F (firstOrder F ids))=links F ids:=by
  let a:Clone F→Clause ℕ:=fun c=>[((first_ F ids c).val,false),((first_ F ids (next F c)).val,true)]
  have cast_:List.ofFn (fun j:Fin (Fintype.card (Clone F))=>a ((firstOrder F ids).rows_.symm j))=
      List.ofFn (fun j:Fin (n+total F)=>a (atOrdinal F ids j)):=by
    apply List.ext_getElem
    · simp only [List.length_ofFn];exact (sameLength (first_ F ids)).symm
    · intro i h k;rw [List.getElem_ofFn,List.getElem_ofFn];rfl
  change (List.ofFn _).map _=_
  rw [List.map_ofFn];change List.ofFn (fun j=>a ((firstOrder F ids).rows_.symm j))=_
  rw [cast_,List.ofFn_add,links];congr 1
  · apply congrArg List.ofFn;funext i;change a (atOrdinal F ids (Fin.castAdd (total F) i))=old F ids i;rw [left]
    rw [show a (root F (ids.symm i))=_ from by_clone F ids (root F (ids.symm i))]
    change old F ids (ids (ids.symm i))=_;rw [Equiv.apply_symm_apply]
  · apply congrArg List.ofFn;funext i;rw [right]
    let q:=(numbering F).symm i
    rw [show a (GlobalParityCloneOrders.at_ F (firstOrder F ids) q)=_ from by_clone F ids _]
    change (read_ F (put F q)).elim _ _=_
    rw [read_put];change occ F ids ((numbering F) ((numbering F).symm i))=_;rw [Equiv.apply_symm_apply]
#print axioms source_
end Paper7.GlobalParityFirstTargets
end

