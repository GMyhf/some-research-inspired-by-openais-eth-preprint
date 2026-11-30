import Paper7.DegreeThreeRegularDegree
import Paper7.DegreeThreeBaseDegree

/-! The three closing vertices of the ring have valence two.
Every other source vertex lies on exactly one alternative arc, as
can be checked from the twelve literal clause-port entries. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular
open Base
open scoped Classical
variable {n m:ℕ}
def selected (N j:ℕ):Prop:=N-3≤j ∧ j<N
def isConnector:Vertex n m→Prop
  | .inr (.inr _)=>True
  | _=>False
theorem chosen (v:Vertex n m):selected (N n m) ((ids n m v).val)↔isConnector v:=by
  rcases v with ⟨v,j⟩|(⟨c,j⟩|i)
  · change selected _ (ids n m (variable_ v j)).val↔False
    rw [id_variable];unfold selected N;simp only [iff_false];intro h;have:=v.isLt;have:=j.isLt;omega
  · change selected _ (ids n m (clause c j)).val↔False
    rw [id_clause];unfold selected N;simp only [iff_false];intro h;have:=c.isLt;have:=j.isLt;omega
  · change selected _ (ids n m (connector i)).val↔True
    rw [id_connector];unfold selected N;simp only [iff_true];have:=i.isLt;constructor <;>omega
def preceding (v:Vertex n m):Vertex n m:=(next (fun _=>0)).symm v
theorem two_arcs (v:Vertex n m):v≠preceding v:=by
  intro eq
  have fixed:next (fun _=>0) v=v:=(congrArg (next (fun _=>0)) eq).trans ((next (fun _=>0)).apply_symm_apply v)
  exact loopless (.inl v) fixed.symm
theorem base_through (v:Vertex n m):Through (graph n m) v:=
  ⟨⟨.inl v,rfl⟩,⟨.inl (preceding v),(next (fun _=>0)).apply_symm_apply v⟩⟩
def ring_ (v:Vertex n m):Fin 2→Edge n m:=![.inl v,.inl (preceding v)]
theorem ring_inside (v:Vertex n m) (i:Fin 2): (graph n m).src (ring_ v i)=v ∨ (graph n m).dst (ring_ v i)=v:=by
  fin_cases i;exact .inl rfl;exact .inr ((next (fun _=>0)).apply_symm_apply v)
theorem ring_covers (v w:Vertex n m) (h:(graph n m).src (.inl w)=v ∨ (graph n m).dst (.inl w)=v):
    ∃i:Fin 2,ring_ v i=.inl w:=by
  rcases h with h|h
  · exact ⟨0,congrArg Sum.inl h.symm⟩
  · exact ⟨1,congrArg Sum.inl (((next (fun _=>0)).symm_apply_eq).mpr h.symm)⟩
theorem ring_inj (v:Vertex n m):Function.Injective (ring_ v):=by
  intro i j eq;fin_cases i <;>fin_cases j
  · rfl
  · exact (two_arcs v (Sum.inl.inj eq)).elim
  · exact (two_arcs v (Sum.inl.inj eq).symm).elim
  · rfl
theorem connectors (i:Fin 3):(graph n m).Degree (connector i)=2:=by
  let v:Vertex n m:=connector i
  apply counted (graph n m) v 2 (ring_ v) (ring_inj v) (ring_inside v)
  rintro (w|e) h
  · exact ring_covers v w h
  · rcases e with a|⟨c,k⟩ <;>simp [v,graph,extraSource,extraTarget,variable_,clause,connector] at h
def triple_ (v:Vertex n m) (a:Extra n m):Fin 3→Edge n m:=![.inl v,.inl (preceding v),.inr a]
theorem extra_degree (v:Vertex n m) (a:Extra n m) (belongs:extraSource a=v ∨ extraTarget a=v):
    (graph n m).Degree v=3:=by
  apply counted (graph n m) v 3 (triple_ v a)
  · intro i j e
    fin_cases i <;>fin_cases j <;>first|rfl|exact (two_arcs v (Sum.inl.inj e)).elim|exact (two_arcs v (Sum.inl.inj e).symm).elim|cases e
  · intro i;fin_cases i
    · exact .inl rfl
    · exact .inr ((next (fun _=>0)).apply_symm_apply v)
    · exact belongs
  · rintro (w|e) h
    · obtain ⟨j,eq⟩:=ring_covers v w h
      fin_cases j
      · exact ⟨0,eq⟩
      · exact ⟨1,eq⟩
    · exact ⟨2,congrArg Sum.inr (extra_incident_unique v a e belongs h)⟩
theorem base_degree (v:Vertex n m):(graph n m).Degree v=if selected (N n m) (ids n m v).val then 2 else 3:=by
  rw [show (selected (N n m) (ids n m v).val)=isConnector v from propext (chosen v)]
  rcases v with ⟨a,j⟩|(⟨c,j⟩|i)
  · simp only [isConnector,if_false];fin_cases j
    · exact extra_degree (variable_ a 0) (.inl a) (.inl rfl)
    · exact extra_degree (variable_ a 1) (.inl a) (.inr rfl)
  · simp only [isConnector,if_false]
    have all_:∀j:Fin 12,∃p:Fin 6×Bool,altPort p=j:=by decide
    obtain ⟨⟨k,b⟩,eq⟩:=all_ j
    cases b with
    | false=>exact extra_degree (clause c j) (.inr (c,k)) (.inl (congrArg (clause c) eq))
    | true=>exact extra_degree (clause c j) (.inr (c,k)) (.inr (congrArg (clause c) eq))
  · simpa only [isConnector,if_true] using (connectors (n:=n) (m:=m) i)
end Paper7.DegreeThreeHamiltonian.Regular
#print axioms Paper7.DegreeThreeHamiltonian.Regular.base_degree
