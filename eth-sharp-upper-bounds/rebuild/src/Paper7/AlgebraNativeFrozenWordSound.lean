import Paper7.AlgebraNativeFrozenWords

/-! Every finite-word frozen return is legal on the actual child words.
Existential representatives are used only in this correctness proof. -/

namespace Paper7.NativeShadow.Frozen

open NativeNetwork NativeCongruence NativeFinite NativeRow
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {S A R J : Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]
  [Algebra TruncatedProbeMenu.Base A] [Fintype J] {N : Net A}
  (D : Order S A R) (G : Frozen S N)

theorem finite_sound (b : Module.Basis J TruncatedProbeMenu.Base A)
    (inj : Function.Injective D.embed) {p w : ℕ} (pw : p+1 ≤ w)
    (kids : (t : G.Point)→G.Probe→G.Choice p t→Fin 64→NativeWords.Word A (G.work p w t))
    (correct : ∀t j β g,down (G.work_nominal p w t) (kids t j β g)=
      NativeWords.reduce A (G.index p t+1) (contraction (G.child D p t j β g))) :
    Legal b w G.poleBudget (numerator (D.coeff.comp D.base) w (fun i=>G.work p w i.1)
      (fun i=>G.work_row p w i.1) (G.jetWords D p w kids)) ∧
    down pw (G.finiteOutput D b p w kids)=NativeWords.reduce A (p+1) (contraction N) := by
  let lifts (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) : A :=
    NativeWords.sectionOf (G.work p w t) (kids t j β g)
  have same : (fun t j β g=>NativeWords.reduce A (G.work p w t) (lifts t j β g))=kids := by
    funext t j β g
    exact NativeWords.section_spec _ _
  have close (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
      Close D.embed (G.index p t+1) (D.embed (lifts t j β g))
        (D.embed (contraction (G.child D p t j β g))) := by
    apply NativeWords.close_of_same
    have he := correct t j β g
    rw [←NativeWords.section_spec (G.work p w t) (kids t j β g),down_reduce] at he
    exact he
  have sound := G.assemble_sound D p (fun t j β g=>D.embed (lifts t j β g)) close
  rw [←G.quotient_assemble D p lifts] at sound
  have actual := finite_correct b D.embed inj (D.coeff.comp D.base) D.rational pw
    (fun i=>G.work p w i.1) (fun i=>G.work_row p w i.1) (G.jetLifts D p lifts)
    (contraction N) sound
  have jets_same : G.jetWords D p w kids=
      fun i=>NativeWords.reduce A (G.work p w i.1) (G.jetLifts D p lifts i) := by
    rw [←same]
    funext i
    exact G.jetWords_reduce D p w lifts i
  rw [←jets_same] at actual
  exact actual

#print axioms finite_sound

end Paper7.NativeShadow.Frozen
