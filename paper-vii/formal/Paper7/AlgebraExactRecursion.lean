import Paper7.AlgebraExactFrame

/-! The entire literal exact Appendix D recursion on the actual child
graphs, with arbitrary valid choices freshly available at every call. -/

namespace Paper7.NativeNetwork

attribute [local instance] Classical.propDecidable
open scoped BigOperators

variable {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra ℚ R]

inductive ExactRun (H : ℕ) (φ : K→+*R) : Net R→Type 1
| leaf (N : Net R) (small : Fintype.card N.E≤H) : ExactRun H φ N
| active (N : Net R) (on : H<Fintype.card N.E) (S : Frame K N)
    (kids : (t:S.Node)→(j:S.Probe)→(β:S.Tuple t)→(g:Fin 64)→ExactRun H φ (S.childAt φ t j β g)) :
    ExactRun H φ N

namespace ExactRun

variable {H : ℕ} {φ : K→+*R} {N : Net R}

noncomputable def execute : {N : Net R}→ExactRun H φ N→R
  | _, .leaf N _ => contraction N
  | _, .active _ _ S kids => S.combine φ (fun t j β g=>execute (kids t j β g))

theorem sound (P : ExactRun H φ N) : P.execute=contraction N := by
  induction P with
  | leaf => rfl
  | active N on S kids ih =>
    simp only [execute,ih]
    exact S.combine_correct φ

noncomputable def fromChoices (H : ℕ) (φ : K→+*R)
    (choose : ∀N : Net R,H<Fintype.card N.E→Frame K N) (N : Net R) : ExactRun H φ N :=
  if h : Fintype.card N.E≤H then .leaf N h else
    let S := choose N (by omega)
    .active N (by omega) S (fun t j β g=>fromChoices H φ choose (S.childAt φ t j β g))
termination_by Fintype.card N.E
decreasing_by apply Frame.smaller

theorem exact_algorithm (H : ℕ) (φ : K→+*R)
    (choose : ∀N : Net R,H<Fintype.card N.E→Frame K N) (N : Net R) :
    (fromChoices H φ choose N).execute=contraction N := sound _

#print axioms sound
#print axioms fromChoices
#print axioms exact_algorithm

end ExactRun
end Paper7.NativeNetwork
