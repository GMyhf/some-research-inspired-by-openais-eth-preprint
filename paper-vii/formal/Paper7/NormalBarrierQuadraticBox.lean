import Paper7.NormalBarrierMatchBox
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The second graph host takes the parity of each undirected quadratic
edge once. Restricting to a full-graph induced crossing matching gives
the actual binary inner product on its independently chosen endpoints. -/

namespace Paper7.NormalBarrier.Crossing
open scoped BigOperators
open DNNF
variable {V:Type} [LinearOrder V] [Fintype V] {G:Graph V} {S:Finset V}

def sortedEdge (p:V×V) : V×V := (min p.1 p.2,max p.1 p.2)
def graphEdges (G:Graph V) := Finset.univ.filter (fun p:V×V => p.1<p.2 ∧ p.2∈G.adj p.1)
def bit (b:Bool) : ZMod 2 := if b then 1 else 0

def quadratic (G:Graph V) (x:V→Bool) := ∑p∈graphEdges G,bit (x p.1)*bit (x p.2)

omit [Fintype V] in
theorem sorted_pair {a c:V} (h:a<c) : sortedEdge (a,c)=(a,c) := by simp [sortedEdge,h.le]
omit [Fintype V] in
theorem sorted_swap (a c:V) : sortedEdge (c,a)=sortedEdge (a,c) := by simp [sortedEdge,min_comm,max_comm]

theorem Matching.sorted_in (M:Matching G S) (p:M.edges) : sortedEdge p.val∈graphEdges G := by
  have e := (M.cross_props p).2.2
  have ne : p.val.1≠p.val.2 := by intro eq; exact (M.cross_props p).2.1 (by simpa only [left,right,eq] using (M.cross_props p).1)
  rcases lt_or_gt_of_ne ne with h|h
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [sortedEdge,min_eq_left h.le,max_eq_right h.le] using And.intro h e⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [sortedEdge,min_eq_right h.le,max_eq_left h.le] using And.intro h (G.symm e)⟩

theorem Matching.sorted_injective (M:Matching G S) : Function.Injective (fun p:M.edges => sortedEdge p.val) := by
  intro p q eq
  have lowest (a:M.edges) : (sortedEdge a.val).1∈ends a.val := by
    rcases le_total a.val.1 a.val.2 with h|h <;> simp [ends,sortedEdge,h]
  apply M.same_if_close (lowest p) (lowest q)
  dsimp only at eq
  rw [eq]; exact Finset.mem_insert_self .. 

theorem Matching.active_edge (M:Matching G S) (x y:M.edges→Bool) (p:V×V) (edge:p∈graphEdges G)
    (a:M.box x y false p.1=true) (c:M.box x y false p.2=true) :
    ∃q:M.edges,sortedEdge q.val=p := by
  obtain ⟨lt,adj⟩ := (Finset.mem_filter.mp edge).2
  obtain ⟨i,hi⟩ := M.in_box x y false (by rw [a]; decide)
  obtain ⟨j,hj⟩ := M.in_box x y false (by rw [c]; decide)
  have eq := M.same_if_close hi hj (Finset.mem_insert_of_mem adj)
  subst j
  refine ⟨i,?_⟩
  rcases Finset.mem_insert.mp hi with hl|hr <;> rcases Finset.mem_insert.mp hj with kl|kr
  · exact (lt.ne (hl.trans kl.symm)).elim
  · have rr := Finset.mem_singleton.mp kr
    have same : i.val=p := Prod.ext hl.symm rr.symm
    rw [same]; exact sorted_pair lt
  · have rr := Finset.mem_singleton.mp hr
    have same : i.val=(p.2,p.1) := Prod.ext kl.symm rr.symm
    rw [same,sorted_swap,sorted_pair lt]
  · exact (lt.ne ((Finset.mem_singleton.mp hr).trans (Finset.mem_singleton.mp kr).symm)).elim

theorem Matching.quadratic_box (M:Matching G S) (x y:M.edges→Bool) :
    quadratic G (M.box x y false)=∑i:M.edges,bit (x i)*bit (y i) := by
  classical
  let f := fun p:V×V => bit (M.box x y false p.1)*bit (M.box x y false p.2)
  let select := fun i:M.edges => sortedEdge i.val
  let T := Finset.univ.image select
  have sub : T⊆graphEdges G := by
    intro p hp; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp; exact M.sorted_in i
  have vanish (p:V×V) (hp:p∈graphEdges G) (omitted:p∉T) : f p=0 := by
    by_cases l:M.box x y false p.1=true <;> by_cases r:M.box x y false p.2=true
    · obtain ⟨i,eq⟩ := M.active_edge x y p hp l r
      exact (omitted (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)).elim
    all_goals simp [f,bit,l,r]
  change (∑p∈graphEdges G,f p)=_
  rw [←Finset.sum_subset sub vanish,Finset.sum_image (fun a _ c _ h => M.sorted_injective h)]
  apply Finset.sum_congr rfl; intro i _
  rcases le_total i.val.1 i.val.2 with le|le
  · simp [f,sortedEdge,min_eq_left le,max_eq_right le,M.box_left,M.box_right]
  · simp [f,sortedEdge,min_eq_right le,max_eq_left le,M.box_left,M.box_right,mul_comm]

theorem edge_budget (G:Graph V) (Δ:ℕ) (deg:∀v,(G.adj v).card≤Δ) : (graphEdges G).card≤Fintype.card V*Δ := by
  let atVertex (v:V) := (G.adj v).image (fun u => (v,u))
  have inside : graphEdges G⊆Finset.univ.biUnion atVertex := by
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨p.1,Finset.mem_univ _,Finset.mem_image.mpr ⟨p.2,(Finset.mem_filter.mp hp).2.2,rfl⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card inside
    _ ≤ ∑v,(atVertex v).card := Finset.card_biUnion_le
    _ ≤ ∑_v:V,Δ := Finset.sum_le_sum fun v _ => Finset.card_image_le.trans (deg v)
    _ = _ := by simp

end Paper7.NormalBarrier.Crossing

#print axioms Paper7.NormalBarrier.Crossing.Matching.quadratic_box
