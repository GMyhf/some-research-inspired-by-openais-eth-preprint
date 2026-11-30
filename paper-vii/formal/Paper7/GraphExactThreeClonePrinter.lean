import Paper7.GraphExactThreePositions
import Paper7.GraphExactThreeNamed

/-! Emit the chronological clauses and both sets of equality links. Every
source-position query, previous-owner comparison, row access and output
literal is counted. -/
namespace Paper7.GraphExactThree.NumberWork
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionOrderedClonePaths PermissionOrderedCloneFormula
open scoped BigOperators
variable {n:ℕ} (F:CNF (Fin n))
def B:=n+F.length+total F+5
def oneRow (i:Fin F.length):Run (Clause (Site n (total F))):=
  let r:=collect F[i].length (fun j=>
    let q:=positionAt F ⟨i,j⟩;let t:=get F[i] j
    ⟨(leaf q.value,t.value.2),q.work+t.work+2⟩)
  ⟨r.value,r.work+(get F i).work+1⟩

theorem oneRow_value (i:Fin F.length):(oneRow F i).value=List.ofFn (fun j:Fin F[i].length=>
    (leaf (numbering F ⟨i,j⟩),F[i][j].2)):=by
  simp only [oneRow,collect,(positionAt_spec ..).1,(get_spec ..).1];rfl

theorem oneRow_cost (i:Fin F.length) (wid:∀c∈F,c.length≤3):(oneRow F i).work≤15*B F:=by
  have width:=wid F[i] (List.getElem_mem ..)
  let f:=fun j:Fin F[i].length=>
    let q:=positionAt F ⟨i,j⟩;let t:=get F[i] j
    (⟨(leaf q.value,t.value.2),q.work+t.work+2⟩:Run ((Site n (total F))×Bool))
  have each (j:Fin F[i].length):(f j).work≤3*B F:=by
    have hp:=(positionAt_spec F ⟨i,j⟩).2
    change (positionAt F ⟨i,j⟩).work+(get F[i] j).work+2≤_
    rw [(get_spec ..).2];unfold B;omega
  change (collect _ f).work+(get F i).work+1≤_
  have coll:=(collect_cost _ _ f each).trans (Nat.mul_le_mul_right _ width)
  rw [(get_spec ..).2];unfold B at *;omega

def moving (i:Fin (total F)):Run (Clause (Site n (total F))):=
  let o:=ownerAt F i;let t:=tipAt (ownerAt F) o.value i.val
  ⟨link t.value (leaf i),o.work+t.work+3⟩
def closing (v:Fin n):Run (Clause (Site n (total F))):=
  let t:=tipAt (ownerAt F) v (total F)
  ⟨link t.value (root_ v),t.work+3⟩

theorem tips (v:Fin n) {j:ℕ} (hj:j≤total F):
    (tipAt (ownerAt F) v j).value=tip (owner_ F) v j ∧ (tipAt (ownerAt F) v j).work≤3*(B F)^2:=by
  obtain ⟨val,bd⟩:=tipAt_spec (ownerAt F) (owner_ F) _ (ownerAt_spec F) v j
  refine ⟨val,bd.trans ?_⟩
  have jm:j≤B F:=by unfold B;omega
  have jm2:2*(total F+F.length+1)+2≤2*B F:=by unfold B;omega
  have prod:=Nat.mul_le_mul jm jm2
  have pp:1≤(B F)^2:=Nat.pow_pos (by unfold B;omega)
  nlinarith only [prod,pp]

theorem move_spec (i:Fin (total F)):(moving F i).value=link (tip (owner_ F) (owner_ F i) i.val) (leaf i) ∧
    (moving F i).work≤5*(B F)^2:=by
  obtain ⟨v,f⟩:=ownerAt_spec F i
  obtain ⟨t,b⟩:=tips F (owner_ F i) i.isLt.le
  simp only [moving,v,t,true_and]
  have small:2*(total F+F.length+1)+3≤2*B F:=by unfold B;omega
  have sq:=Nat.mul_le_mul_left (B F) (show 1≤B F by unfold B;omega)
  rw [Nat.mul_one,←pow_two] at sq;omega

theorem close_spec (v:Fin n):(closing F v).value=link (tip (owner_ F) v (total F)) (root_ v) ∧
    (closing F v).work≤5*(B F)^2:=by
  obtain ⟨t,b⟩:=tips F v (le_refl _)
  simp only [closing,t,true_and]
  have sq:=Nat.pow_le_pow_left (show 3≤B F by unfold B;omega) 2
  omega

def emit:Run (CNF (Fin (n+(n+total F)))):=
  let a:=collect F.length (oneRow F)
  let s:=collect n (fun v:Fin n=>(⟨link (root_ v) (anchor v),3⟩:Run (Clause (Site n (total F)))))
  let m:=collect (total F) (moving F)
  let e:=collect n (closing F)
  let rows:=a.value++((s.value++m.value)++e.value)
  ⟨rename (order n (total F)) rows,a.work+s.work+m.work+e.work+
    3*(a.value.length+s.value.length+m.value.length+e.value.length)+(rows.map List.length).sum⟩

theorem emit_value:(emit F).value=PermissionOrderedCloneFormula.formula F:=by
  simp only [emit,PermissionOrderedCloneFormula.formula,core,copies,cycles,starts,moves,closes,
    collect,oneRow_value,(move_spec ..).1,(close_spec ..).1]

theorem emit_cost (wid:∀c∈F,c.length≤3):(emit F).work≤32*(B F)^3:=by
  let a:=collect F.length (oneRow F)
  let s:=collect n (fun v:Fin n=>(⟨link (root_ v) (anchor v),3⟩:Run (Clause (Site n (total F)))))
  let m:=collect (total F) (moving F)
  let e:=collect n (closing F)
  let rows:=a.value++((s.value++m.value)++e.value)
  have aa:=collect_cost _ _ (oneRow F) (fun i=>oneRow_cost F i wid)
  have ss: s.work≤n*4:=collect_cost _ 3 _ (fun _=>le_refl _)
  have mm:=collect_cost _ _ (moving F) (fun i=>(move_spec F i).2)
  have ee:=collect_cost _ _ (closing F) (fun i=>(close_spec F i).2)
  have val_:rename (order n (total F)) rows=PermissionOrderedCloneFormula.formula F:=emit_value F
  have width:∀c∈rows,c.length≤3:=by
    intro c hc
    have mem_:c.map (fun l=>(order n (total F) l.1,l.2))∈rename (order n (total F)) rows:=List.mem_map.mpr ⟨c,hc,rfl⟩
    rw [val_] at mem_
    simpa using width_ F wid _ mem_
  have cnt:=MatchingCNF.literal_count_bound rows 3 width
  have len_:rows.length=F.length+n+total F+n:=by simp [rows,a,s,m,e,collect];omega
  change a.work+s.work+m.work+e.work+3*(a.value.length+s.value.length+m.value.length+e.value.length)+(rows.map List.length).sum≤_
  rw [len_] at cnt
  change a.work≤_ at aa;change m.work≤_ at mm;change e.work≤_ at ee
  simp only [a,s,m,e,collect,List.length_ofFn]
  dsimp only [a,s,m,e,collect] at aa ss mm ee
  unfold B at *;nlinarith

end Paper7.GraphExactThree.NumberWork
#print axioms Paper7.GraphExactThree.NumberWork.emit_value
#print axioms Paper7.GraphExactThree.NumberWork.emit_cost
