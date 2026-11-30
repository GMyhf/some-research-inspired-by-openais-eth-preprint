import Paper7.AlgebraNativeRevalue
import Paper7.AlgebraNativeWorkingWidths

/-! One fixed frozen tree evaluated on its original varying entries.
The active-node program uses only the unchanged public frame; evaluation
of the input homomorphism occurs only in the inherited leaf entries. -/

namespace Paper7.NativeShadow.Run

open NativeNetwork NativeFinite NativeRow
attribute [local instance] Classical.propDecidable

variable {S A B R K J : Type} [CommRing S] [CommRing A] [CommRing B]
  [CommRing R] [CommRing K] [Algebra ℚ R] [Algebra ℚ K]
  [Algebra TruncatedProbeMenu.Base B] [Fintype J]
  (b : Module.Basis J TruncatedProbeMenu.Base B)
  {D : Order S A R} (D' : Order S B K) (f : A→+*B)
  {H p : ℕ} {N : Net A}

noncomputable def inputWords : {p : ℕ}→{N : Net A}→Run D H p N→(w : ℕ)→NativeWords.Word B w
  | _,_,.leaf _ N _,w => leafWord (NativeNetwork.revalue f N) w
  | _,_,.active p _ _ G kids,w =>
      (G.revalue (fun _=>0 : A→B)).finiteOutput D' b p w
        (fun t j β g=>inputWords (kids t j β g) (G.work p w t))

noncomputable def inputLegal : {p : ℕ}→{N : Net A}→Run D H p N→ℕ→Prop
  | _,_,.leaf _ _ _,_ => True
  | _,_,.active p _ _ G kids,w =>
      Legal b w G.poleBudget
        (numerator (D'.coeff.comp D'.base) w (fun i=>G.work p w i.1)
          (fun i=>G.work_row p w i.1)
          ((G.revalue (fun _=>0 : A→B)).jetWords D' p w
            (fun t j β g=>inputWords b D' f (kids t j β g) (G.work p w t)))) ∧
      ∀t j β g,inputLegal (kids t j β g) (G.work p w t)

theorem input_safe (compatible : Compatible D D' f) (inj : Function.Injective D'.embed)
    (T : Run D H p N) (w : ℕ) (pw : p+1 ≤ w) :
    inputLegal b D' f T w ∧
      down pw (inputWords b D' f T w)=NativeWords.reduce B (p+1) (f (contraction N)) := by
  induction T generalizing w with
  | leaf p N _ =>
    refine ⟨True.intro,?_⟩
    change down pw (leafWord (NativeNetwork.revalue f N) w)=_
    rw [leafWord_reduce,down_reduce,revalue_contraction]
  | active p N _ G kids ih =>
    have child (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :=
      ih t j β g (G.work p w t) (G.work_nominal p w t)
    have child_eq (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
        down (G.work_nominal p w t) (inputWords b D' f (kids t j β g) (G.work p w t))=
          NativeWords.reduce B (G.index p t+1) (contraction ((G.revalue f).child D' p t j β g)) := by
      rw [G.child_revalue D D' f compatible,revalue_contraction]
      exact (child t j β g).2
    have node := (G.revalue f).finite_sound D' b inj pw
      (fun t j β g=>inputWords b D' f (kids t j β g) (G.work p w t)) child_eq
    refine ⟨⟨node.1,fun t j β g=>(child t j β g).1⟩,?_⟩
    simpa only [revalue_contraction] using node.2

theorem input_root (compatible : Compatible D D' f) (inj : Function.Injective D'.embed)
    (T : Run D H p N) :
    inputLegal b D' f T (p+1) ∧
      inputWords b D' f T (p+1)=NativeWords.reduce B (p+1) (f (contraction N)) := by
  have h := input_safe b D' f compatible inj T (p+1) le_rfl
  refine ⟨h.1,?_⟩
  have id : down (A:=B) (le_refl (p+1))=RingHom.id (NativeWords.Word B (p+1)) := by
    apply RingHom.ext
    intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  simpa only [id,RingHom.id_apply] using h.2

#print axioms input_safe
#print axioms input_root

end Paper7.NativeShadow.Run
