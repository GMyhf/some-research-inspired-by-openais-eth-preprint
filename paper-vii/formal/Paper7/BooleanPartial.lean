import Paper7.BooleanSelectors
import Mathlib.Algebra.MvPolynomial.Variables

/-! Costed multilinearization when k explicitly identified coordinates
are the only exceptional ones after every Boolean restriction. -/

namespace Paper7.BooleanPartial

open TreeDescent MvPolynomial BooleanSection BooleanSelectors
open scoped BigOperators Classical

variable {R : Type*} [CommRing R] {J : Type} [Fintype J] [DecidableEq J] {k : ℕ}

def restrict (p : Circuit R (Fin k ⊕ J) Unit) (a : Fin k → Bool) :
    Circuit R (Fin k ⊕ J) Unit :=
  .seq (.wiring (Sum.elim (fun i => .inr (bitValue (a i))) (fun j => .inl (.inr j)))) p

noncomputable def restricted (p : Circuit R (Fin k ⊕ J) Unit) (a : Fin k → Bool) : MvPolynomial J R :=
  p.evalMap C (Sum.elim (fun i => C (bitValue (a i))) X) ()

def compile (p : Circuit R (Fin k ⊕ J) Unit) : Circuit R (Fin k ⊕ J) Unit :=
  select k Sum.inl (restrict p)

omit [Fintype J] [DecidableEq J] in
theorem restriction_formal (p : Circuit R (Fin k ⊕ J) Unit) (a : Fin k → Bool) :
    (restrict p a).evalMap C X ()=rename Sum.inr (restricted p a) := by
  change _=(rename (Sum.inr : J → Fin k ⊕ J)).toRingHom
    (p.evalMap C (Sum.elim (fun i => C (bitValue (a i))) X) ())
  rw [BooleanSelectors.map_eval]
  have hc : (rename (Sum.inr : J → Fin k ⊕ J) :
      MvPolynomial J R →ₐ[R] MvPolynomial (Fin k ⊕ J) R).toRingHom.comp C=C := by
    ext r; simp
  rw [hc]
  unfold restrict
  simp only [Circuit.evalMap,Wire.evalMap]
  congr 1
  funext v
  cases v <;> simp

omit [Fintype J] [DecidableEq J] in
theorem formal_value {I O : Type} (p : Circuit R I O) (x : I → R) (o : O) :
    eval x (p.evalMap C X o)=p.evalMap (RingHom.id R) x o := by
  have hh := map_eval (eval x) C p X o
  have hc : (eval x).comp C=RingHom.id R := by
    ext r; simp
  rw [hc] at hh
  simpa [Function.comp_def] using hh

omit [Fintype J] [DecidableEq J] in
theorem cost (p : Circuit R (Fin k ⊕ J) Unit) :
    (compile p).gates+4≤2^k*(p.gates+4) := by
  apply BooleanSelectors.cost
  intro a
  simp [restrict,Circuit.gates]

omit [Fintype J] [DecidableEq J] in
theorem rename_excluded (P : MvPolynomial J R) (i : Fin k) :
    (rename Sum.inr P : MvPolynomial (Fin k ⊕ J) R).degreeOf (.inl i)=0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_le_iff]
  intro d hd
  have hn : Sum.inl i∉(rename Sum.inr P : MvPolynomial (Fin k ⊕ J) R).vars := by
    intro h
    obtain ⟨j,_,he⟩ := mem_vars_rename Sum.inr P h
    exact Sum.noConfusion he
  exact (mem_support_notMem_vars_zero hd hn).le

omit [Fintype J] in
theorem multiaffine (p : Circuit R (Fin k ⊕ J) Unit)
    (hp : ∀ a j, (restricted p a).degreeOf j≤1) :
    ∀ i, ((compile p).evalMap C X ()).degreeOf i≤1 := by
  intro i
  cases i with
  | inl j =>
    have hh := BooleanSelectors.degree k Sum.inl (restrict p) (.inl j) 0 (by
      intro a
      rw [restriction_formal,rename_excluded])
    simpa [compile] using hh
  | inr j =>
    have hh := BooleanSelectors.degree k Sum.inl (restrict p) (.inr j) 1 (by
      intro a
      rw [restriction_formal,degreeOf_rename_of_injective Sum.inr_injective]
      exact hp a j)
    simpa [compile] using hh

omit [Fintype J] [DecidableEq J] in
theorem boolean_values (p : Circuit R (Fin k ⊕ J) Unit) (u : (Fin k ⊕ J) → Bool) :
    eval (fun i => bitValue (u i)) ((compile p).evalMap C X ())=
      eval (fun i => bitValue (u i)) (p.evalMap C X ()) := by
  rw [formal_value,formal_value,compile,boolean_value]
  unfold restrict
  simp only [Circuit.evalMap,Wire.evalMap]
  congr 1
  funext i
  cases i <;> rfl

theorem canonical (p : Circuit R (Fin k ⊕ J) Unit)
    (hp : ∀ a j, (restricted p a).degreeOf j≤1) :
    (compile p).evalMap C X ()=BooleanMultilinear.linearize (p.evalMap C X ()) := by
  apply BooleanMultilinear.uniqueness _ _ (multiaffine p hp) (BooleanMultilinear.linearize_degree _)
  intro u
  rw [boolean_values,BooleanMultilinear.value]

theorem costed_canonical (p : Circuit R (Fin k ⊕ J) Unit)
    (hp : ∀ a j, (restricted p a).degreeOf j≤1) :
    ∃ q : Circuit R (Fin k ⊕ J) Unit,
      q.gates+4≤2^k*(p.gates+4) ∧
      q.evalMap C X ()=BooleanMultilinear.linearize (p.evalMap C X ()) :=
  ⟨compile p,cost p,canonical p hp⟩

#print axioms restriction_formal
#print axioms cost
#print axioms multiaffine
#print axioms boolean_values
#print axioms canonical
#print axioms costed_canonical

end Paper7.BooleanPartial
