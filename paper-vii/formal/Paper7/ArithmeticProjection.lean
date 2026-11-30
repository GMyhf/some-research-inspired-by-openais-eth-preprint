import Paper7.BooleanSelectors

namespace Paper7.ArithmeticProjection

open TreeDescent MvPolynomial

variable {I J H K : Type} [CommRing K]

noncomputable def project (w : J → Wire K I) : MvPolynomial J K →+* MvPolynomial I K :=
  eval₂Hom C (fun j => Wire.evalMap C X (w j))

@[simp] theorem project_C (w : J → Wire K I) (a : K) : project w (C a)=C a := by simp [project]

@[simp] theorem project_X (w : J → Wire K I) (j : J) : project w (X j)=Wire.evalMap C X (w j) := by
  simp [project]

def circuit (w : J → Wire K I) (c : Circuit K J Unit) : Circuit K I Unit :=
  .seq (.wiring w) c

omit [CommRing K] in
theorem cost (w : J → Wire K I) (c : Circuit K J Unit) : (circuit w c).gates=c.gates := by
  simp [circuit,Circuit.gates]

theorem correct (w : J → Wire K I) (c : Circuit K J Unit) :
    (circuit w c).evalMap C X ()=project w (c.evalMap C X ()) := by
  have hh := BooleanSelectors.map_eval (project w) C c X ()
  have hc : (project w).comp C=C := by ext a; simp
  have hx : project w ∘ X=(fun j => Wire.evalMap C X (w j)) := by funext j; simp
  rw [hc,hx] at hh
  exact hh.symm

def compose (w : J → Wire K I) (v : H → Wire K J) : H → Wire K I :=
  fun h => (v h).elim w Sum.inr

theorem composition (w : J → Wire K I) (v : H → Wire K J) (P : MvPolynomial H K) :
    project w (project v P)=project (compose w v) P := by
  have hh : (project w).comp (project v)=project (compose w v) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro h
      simp only [RingHom.comp_apply,project_X]
      cases hv : v h <;> simp [compose,Wire.evalMap,hv]
  exact RingHom.congr_fun hh P

theorem identity (P : MvPolynomial I K) : project Sum.inl P=P := by
  have hh : project (K:=K) (Sum.inl : I → I⊕K)=RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; simp [Wire.evalMap]
  exact RingHom.congr_fun hh P

theorem rename (r : I → J) (P : MvPolynomial I K) :
    project (fun i => .inl (r i)) P=MvPolynomial.rename r P := by
  have hh : project (K:=K) (fun i => Sum.inl (r i))=(MvPolynomial.rename r).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; simp [Wire.evalMap]
  exact RingHom.congr_fun hh P

#print axioms correct
#print axioms composition

end Paper7.ArithmeticProjection
