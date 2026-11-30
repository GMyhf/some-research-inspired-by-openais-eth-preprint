import Paper7.DegreeThreeTour
import Paper7.DegreeThreeXorPermutation

/-! Literal replacement of two named directed edges by the original
eight new vertices and fourteen edges of the exclusive-or gadget. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.XorGraph
open Equiv Equiv.Perm
open scoped Classical

variable {V E:Type}
abbrev Retained (a b:E):={e:E // e≠a ∧ e≠b}
abbrev Edges (a b:E):=Retained a b ⊕ Fin 14

def source (G:Graph V E) (a b:E):Fin 14→(V⊕Fin 8):=
  ![.inl (G.src a),.inr 6,.inl (G.src b),.inr 1,
    .inr 0,.inr 1,.inr 2,.inr 2,.inr 3,.inr 4,.inr 5,.inr 5,.inr 6,.inr 7]
def target (G:Graph V E) (a b:E):Fin 14→(V⊕Fin 8):=
  ![.inr 0,.inl (G.dst a),.inr 7,.inl (G.dst b),
    .inr 1,.inr 3,.inr 0,.inr 4,.inr 2,.inr 5,.inr 3,.inr 7,.inr 4,.inr 6]

def graph (G:Graph V E) (a b:E):Graph (V⊕Fin 8) (Edges a b) where
  src:=Sum.elim (fun e=>.inl (G.src e.val)) (source G a b)
  dst:=Sum.elim (fun e=>.inl (G.dst e.val)) (target G a b)

def successors (G:Graph V E) (a b:E) (i:Fin 8) (v:V⊕Fin 8):Prop:=
  match i.val with
  | 0=>v=.inr 1
  | 1=>v=.inr 3 ∨ v=.inl (G.dst b)
  | 2=>v=.inr 0 ∨ v=.inr 4
  | 3=>v=.inr 2
  | 4=>v=.inr 5
  | 5=>v=.inr 3 ∨ v=.inr 7
  | 6=>v=.inr 4 ∨ v=.inl (G.dst a)
  | _=>v=.inr 6

def predecessors (G:Graph V E) (a b:E) (i:Fin 8) (v:V⊕Fin 8):Prop:=
  match i.val with
  | 0=>v=.inl (G.src a) ∨ v=.inr 2
  | 1=>v=.inr 0
  | 2=>v=.inr 3
  | 3=>v=.inr 1 ∨ v=.inr 5
  | 4=>v=.inr 2 ∨ v=.inr 6
  | 5=>v=.inr 4
  | 6=>v=.inr 7
  | _=>v=.inr 5 ∨ v=.inl (G.src b)

theorem outgoing (G:Graph V E) (a b:E) (i:Fin 8) (e:Edges a b)
    (at_:(graph G a b).src e=.inr i):successors G a b i ((graph G a b).dst e):=by
  rcases e with e|j
  · cases at_
  · fin_cases j <;>fin_cases i <;>simp [graph,source,target,successors] at at_ ⊢

theorem incoming (G:Graph V E) (a b:E) (i:Fin 8) (e:Edges a b)
    (at_:(graph G a b).dst e=.inr i):predecessors G a b i ((graph G a b).src e):=by
  rcases e with e|j
  · cases at_
  · fin_cases j <;>fin_cases i <;>simp [graph,source,target,predecessors] at at_ ⊢

theorem local_ (G:Graph V E) (a b:E) (t:(graph G a b).Tour):
    Xor.Local t.next Xor.points (.inl (G.src a)) (.inl (G.src b))
      (.inl (G.dst a)) (.inl (G.dst b)):=by
  have out (i:Fin 8):successors G a b i (t.next (.inr i)):=by
    rw [←t.target]
    exact outgoing G a b i _ (t.source _)
  have enter (i:Fin 8):predecessors G a b i (t.next.symm (.inr i)):=by
    have eq:(graph G a b).dst (t.edge (t.next.symm (.inr i)))=.inr i:=by
      rw [t.target,apply_symm_apply]
    rw [←t.source (t.next.symm (.inr i))]
    exact incoming G a b i _ eq
  exact ⟨out 0,out 1,out 2,out 3,out 4,out 5,out 6,out 7,enter 0,enter 3,enter 4,enter 7⟩

variable [Fintype V]

theorem routes (G:Graph V E) (a b:E) (t:(graph G a b).Tour):
    (Xor.forward t.next Xor.points (.inl (G.src a)) (.inl (G.dst a)) ∧
      t.next (.inl (G.src b))≠.inr 7) ∨
    (Xor.backward t.next Xor.points (.inl (G.src b)) (.inl (G.dst b)) ∧
      t.next (.inl (G.src a))≠.inr 0):=by
  apply Xor.exclusive t.next t.spanning (by simp only [Fintype.card_sum,Fintype.card_fin];omega)
    Xor.points (.inl (G.src a)) (.inl (G.src b)) (.inl (G.dst a)) (.inl (G.dst b))
  · intro i;exact ⟨by simp [Xor.points],by simp [Xor.points]⟩
  · exact local_ G a b t

end Paper7.DegreeThreeHamiltonian.XorGraph
#print axioms Paper7.DegreeThreeHamiltonian.XorGraph.routes
