import NativeBucketMeaning
import NativeBucketMenu
import Mathlib.Algebra.BigOperators.Fin

namespace SharpETH.Compact.NativeBucket.Width.Menu
open SharpETH.Compact.NativeBalancedBlock
open SharpETH.Compact.NativeIncidenceEnvelope
open NativeHighTerm (mask)
open scoped BigOperators

abbrev Row (q : Query) := Fin q.rows.length

def terms (q : Query) (i : Row q) := q.rows[i.val]'i.isLt
def rowScope (q : Query) (i : Row q) := scope (terms q i)
def totalN (q : Query) := ∑ i : Row q,(rowScope q i).card

theorem count_cells (a : NativeBucket.Job) :
    a.Ngh = ∑ i : Row a.q,(a.cells[i.val]'(by rw [cells_length];exact i.isLt)).card := by
  have eq : a.cells.map Finset.card =
      List.ofFn (fun i : Row a.q=>(a.cells[i.val]'(by rw [cells_length];exact i.isLt)).card) := by
    apply List.ext_getElem
    · rw [List.length_map,List.length_ofFn,cells_length]
    · intro j hj h
      simp only [List.getElem_map,List.getElem_ofFn]
  rw [NativeBucket.Job.Ngh,eq,List.sum_ofFn]

def leftOwner (a : Base) (i : Row a.q) : Fin a.J :=
  owner ⟨a.q.rows.length,a.J,0,a.pos⟩ i
def rightOwner (a : Base) (i : Fin a.q.n) : Fin a.J :=
  owner ⟨a.q.n,a.J,0,a.pos⟩ i

theorem actual_filter (a : Base) (d : Fin a.J × Fin a.J → Nat)
    (q : Fin a.J × Fin a.J) (i : Row a.q) :
    let b := (sAt a d q).b
    b.cells[i.val]'(by rw [cells_length];exact i.isLt) =
      (rowScope a.q i).filter (fun v=>(leftOwner a i,rightOwner a v)=q) := by
  intro b
  ext v
  rw [cell_membership,Finset.mem_filter,rowScope,scope_mem]
  have l := block_owner b.rowsBlock i
  have r := block_owner b.varsBlock v
  have el : i∈b.rowsBlock.set ↔ leftOwner a i=q.1 := l.trans (Fin.ext_iff ..).symm
  have er : v∈b.varsBlock.set ↔ rightOwner a v=q.2 := r.trans (Fin.ext_iff ..).symm
  rw [el,er,Prod.mk.injEq]
  unfold terms; tauto

theorem total_exact (a : Base) (d : Fin a.J × Fin a.J → Nat) :
    (∑ q, (sAt a d q).b.Ngh)=totalN a.q := by
  classical
  unfold totalN
  simp only [count_cells,actual_filter]
  let f := fun (q : Fin a.J × Fin a.J) (i : Row a.q) =>
    ((rowScope a.q i).filter (fun v=>(leftOwner a i,rightOwner a v)=q)).card
  change (∑ q, ∑ i, f q i) = _
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=f)]
  change (∑ i, ∑ q, ((rowScope a.q i).filter
    (fun v=>(leftOwner a i,rightOwner a v)=q)).card) = _
  apply Finset.sum_congr rfl
  intro i _
  let c := fun v : Fin a.q.n=>(leftOwner a i,rightOwner a v)
  have eq := Finset.sum_card_fiberwise_eq_card_filter (rowScope a.q i)
    (Finset.univ : Finset (Fin a.J×Fin a.J)) c
  simpa [c] using eq

theorem mode_budget_actual (a : Base) (d : Fin a.J × Fin a.J → Nat) (K : Nat)
    (hlegal : ∀ q, d q≤(sAt a d q).b.Ngh) (hc : ∑ q, d q≤K) :
    (∑ q, (sAt a d q).width) ≤ a.J*a.J+Nat.log 2 ((totalN a.q+K).choose K) := by
  have b:=mode_budget a d K hlegal hc
  rwa [total_exact] at b

#print axioms actual_filter
#print axioms total_exact
#print axioms mode_budget_actual
end SharpETH.Compact.NativeBucket.Width.Menu