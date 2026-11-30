import Paper7.DegreeThreeXorGraph

/-! Each new gadget edge is uniquely determined by its two endpoints;
at an old vertex only the two entry edges or retained old edges occur. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.XorGraph
open Equiv Equiv.Perm
open scoped Classical
variable {V E:Type} (G:Graph V E) (a b:E)

theorem new_only (e:Edges a b) (i:Fin 14)
    (src:(graph G a b).src e=source G a b i)
    (dst:(graph G a b).dst e=target G a b i):e=.inr i:=by
  rcases e with e|j
  · fin_cases i <;>simp [graph,source,target] at src dst
  · fin_cases j <;>fin_cases i <;>simp [graph,source,target] at src dst ⊢

theorem used_new (t:(graph G a b).Tour) (i:Fin 14):
    t.Uses (.inr i) ↔ t.next (source G a b i)=target G a b i:=by
  constructor
  · exact t.used_target _
  · intro eq
    exact new_only G a b (t.edge (source G a b i)) i (t.source _)
      ((t.target _).trans eq)

theorem old_source (e:Edges a b) (x:V) (src:(graph G a b).src e=.inl x):
    (∃r:Retained a b,e=.inl r ∧ G.src r.val=x) ∨
      (e=.inr 0 ∧ G.src a=x) ∨ (e=.inr 2 ∧ G.src b=x):=by
  rcases e with e|j
  · exact .inl ⟨e,rfl,Sum.inl.inj src⟩
  · fin_cases j <;>simp [graph,source] at src ⊢ <;>assumption

def decode:Edges a b→E
  | .inl e=>e.val
  | .inr i=>if i=2 then b else a

theorem decode_source (t:(graph G a b).Tour) (x:V):
    G.src (decode a b (t.edge (.inl x)))=x:=by
  rcases old_source G a b _ x (t.source _) with ⟨e,eq,src⟩|⟨eq,src⟩|⟨eq,src⟩
  · rw [eq];exact src
  · rw [eq];exact src
  · rw [eq];exact src

end Paper7.DegreeThreeHamiltonian.XorGraph
#print axioms Paper7.DegreeThreeHamiltonian.XorGraph.new_only
#print axioms Paper7.DegreeThreeHamiltonian.XorGraph.decode_source
