import Paper7.DNNFOriginalCNF

/-! Under the original primal-decomposition hypotheses, left-first
search through actual bags finds exactly the existing routed owner.
This permits a linear physical pass over bag banks for each clause. -/
namespace Paper7.DNNF.OrdinaryTree.Tree
open Finset

def ordered : (s : Tree V)→List s.Vertex
  | .single _=>[()]
  | .attach l r=>(ordered l).map Sum.inl++(ordered r).map Sum.inr

def contains [DecidableEq V] (s : Tree V) (vars : Finset V) (i : s.Vertex):=decide (vars⊆s.atBag i)

theorem missed [DecidableEq V] (s : Tree V) (vars : Finset V) (outside : ¬vars⊆s.scope) :
    (ordered s).find? (contains s vars)=none := by
  apply List.find?_eq_none.mpr
  intro i _ h
  have inc : vars⊆s.atBag i:=of_decide_eq_true h
  exact outside (fun v hv=>(scope_iff s v).mpr ⟨i,inc hv⟩)

theorem first_owner [DecidableEq V] (s : Tree V) (vars : Finset V) (conn : s.connected) (cover : s.covers vars) :
    (ordered s).find? (contains s vars)=some (s.locate vars) := by
  induction s with
  | single b=>
    have seen:=locate_contains (.single b) vars conn cover
    have present : contains (.single b) vars ()=true:=decide_eq_true seen
    simp [ordered,locate,present]
  | attach l r lh rh=>
    obtain ⟨lc,rc,_⟩:=(connected_iff l r).mp conn
    have testLeft : contains (.attach l r) vars ∘ Sum.inl=contains l vars:=rfl
    have testRight : contains (.attach l r) vars ∘ Sum.inr=contains r vars:=rfl
    rw [ordered,List.find?_append,List.find?_map,List.find?_map,testLeft,testRight]
    by_cases good : vars⊆l.scope
    · rw [lh lc (covers_left l r conn vars cover good)]
      simp [locate,good]
    · rw [missed l vars good,rh rc (covers_right l r conn vars cover good)]
      simp [locate,good]

end Paper7.DNNF.OrdinaryTree.Tree
#print axioms Paper7.DNNF.OrdinaryTree.Tree.first_owner
