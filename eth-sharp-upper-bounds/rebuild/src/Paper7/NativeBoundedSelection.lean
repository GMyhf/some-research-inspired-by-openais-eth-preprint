import Paper7.WordMultiTapeRowTemplate
import Mathlib.Logic.Basic

/-! A bounded real scan with a unique successful tuple emits exactly
that tuple's program. The candidate is proved unique, not supplied to
the machine as a selected index. -/
namespace Paper7.NativeBoundedSelection

theorem range_single (N i : ℕ) (f:ℕ→List α) (inside:i<N)
    (empty:∀j,j<N → j≠i → f j=[]):
    (List.range N).flatMap f=f i:=by
  induction N with
  | zero=>omega
  | succ N ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    by_cases last_:i=N
    · subst i
      have prior:(List.range N).flatMap f=[]:=by
        apply List.flatMap_eq_nil_iff.mpr
        intro j hj
        exact empty j (by have:=List.mem_range.mp hj;omega) (by have:=List.mem_range.mp hj;omega)
      rw [prior,List.nil_append]
    · rw [ih (by omega) (fun j hj ne=>empty j (by omega) ne),empty N (by omega) (Ne.symm last_),List.append_nil]

theorem triple {G U S g u s:ℕ} (P:ℕ→ℕ→ℕ→Prop) [∀i j k,Decidable (P i j k)]
    (f:ℕ→ℕ→ℕ→List α) (hg:g<G) (hu:u<U) (hs:s<S)
    (hit:P g u s) (unique:∀i j k,P i j k → i=g ∧ j=u ∧ k=s):
    (List.range G).flatMap (fun i=>(List.range U).flatMap (fun j=>
      (List.range S).flatMap (fun k=>if P i j k then f i j k else [])))=f g u s:=by
  rw [range_single G g _ hg]
  · rw [range_single U u _ hu]
    · rw [range_single S s _ hs]
      · simp only [if_pos hit]
      · intro k hk ne
        exact if_neg (fun h=>ne (unique g u k h).2.2)
    · intro j hj ne
      apply List.flatMap_eq_nil_iff.mpr
      intro k hk
      exact if_neg (fun h=>ne (unique g j k h).2.1)
  · intro i hi ne
    apply List.flatMap_eq_nil_iff.mpr
    intro j hj
    apply List.flatMap_eq_nil_iff.mpr
    intro k hk
    exact if_neg (fun h=>ne (unique i j k h).1)

#print axioms triple
end Paper7.NativeBoundedSelection
