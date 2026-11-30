import Paper7.GlobalParityClauseIndex
import Paper7.GlobalParityChronologicalRanks

/-! The flattened source positions used by the counter program are
the actual numbered dependent literal positions, including formulas
with empty clauses and declared-but-absent variables. -/
namespace Paper7.GlobalParityFlattenPositions
open GlobalParityWeightedPositions DefinitionalCNF CNFCloning PermissionDiagonalOrder
theorem len (F:CNF V):(F.flatten).length=total F:=by induction F with | nil=>rfl | cons c F ih=>rw [List.flatten_cons,List.length_append,ih];rfl
theorem entry (F:CNF V) (p:Position F):
    F.flatten[(numbering F p).val]'((numbering F p).isLt.trans_eq (len F).symm)=F[p.1][p.2]:=by
  induction F with
  | nil=>exact Fin.elim0 p.1
  | cons c F ih=>
    rcases p with ⟨r,j⟩;induction r using Fin.cases with
    | zero=>change (c++F.flatten)[j.val]'_ =c[j.val]'_;rw [List.getElem_append_left (show j.val<c.length from j.isLt)]
    | succ r=>change (c++F.flatten)[c.length+(numbering F ⟨r,j⟩).val]'_=F[r][j]
              rw [List.getElem_append_right (by omega)];simpa using ih ⟨r,j⟩
theorem all_ (F:CNF V):F.flatten=List.ofFn (fun i:Fin (total F)=>let p:Position F:=(numbering F).symm i;F[p.1][p.2]):=by
  apply List.ext_getElem
  · rw [len,List.length_ofFn]
  · intro j hj _;let i:Fin (total F):=⟨j,by rwa [←len]⟩
    rw [List.getElem_ofFn];have a:=entry F ((numbering F).symm i)
    simp only [Equiv.apply_symm_apply] at a;exact a
theorem taglen (w:X→ℕ) (b:ℕ) (l:List X):(tag w b l).length=l.length:=by
  induction l generalizing b with | nil=>rfl | cons a l ih=>simp only [tag,List.length_cons,ih]
theorem enumerate (b:ℕ) (f:Fin n→X):
    tag (fun _=>1) b (List.ofFn f)=List.ofFn (fun j=>(b+j.val,f j)):=by
  induction n generalizing b with
  | zero=>rfl
  | succ n ih=>
    rw [List.ofFn_succ,tag,ih,List.ofFn_succ]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ];congr 2;funext j;congr 1;omega
def atom (F:CNF V) (ids:V→ℕ) (i:Fin (total F)):ℕ×(ℕ×Bool):=
  let p:Position F:=(numbering F).symm i;(i.val,(ids (owner F p),F[p.1][p.2].2))
theorem table (F:CNF V) (ids:V→ℕ):
    tag (fun _=>1) 0 (rename ids F).flatten=List.ofFn (atom F ids):=by
  have e:(rename ids F).flatten=F.flatten.map (fun x=>(ids x.1,x.2)):=by
    rw [List.map_flatten];rfl
  rw [e,all_ F,List.map_ofFn,enumerate]
  apply congrArg List.ofFn;funext j;change (0+j.val,_)=_;rw [Nat.zero_add];rfl
#print axioms entry
#print axioms table
end Paper7.GlobalParityFlattenPositions

