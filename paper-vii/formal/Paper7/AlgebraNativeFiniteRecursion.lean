import Paper7.AlgebraNativeFrozenWordSound

/-! All nodes of the existing frozen tree evaluated at finite widths.
Leaves perform the original finite sum of products at their requested
width; active calls retain their original modes and child networks. -/

namespace Paper7.NativeShadow.Run

open NativeNetwork NativeFinite NativeRow
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {S A R J : Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]
  [Algebra TruncatedProbeMenu.Base A] [Fintype J]
  (b : Module.Basis J TruncatedProbeMenu.Base A)
  {D : Order S A R} {H p : ℕ} {N : Net A}

noncomputable def leafWord (N : Net A) (w : ℕ) : NativeWords.Word A w :=
  ∑x : N.E→Bool,(∏v,NativeWords.reduce A w (N.lval v x))*
    ∏v,NativeWords.reduce A w (N.rval v x)

omit [Algebra TruncatedProbeMenu.Base A] in
theorem leafWord_reduce (N : Net A) (w : ℕ) : leafWord N w=NativeWords.reduce A w (contraction N) := by
  simp only [leafWord,contraction,map_sum,map_mul,map_prod]

noncomputable def words : {p : ℕ}→{N : Net A}→Run D H p N→(w : ℕ)→NativeWords.Word A w
  | _,_,.leaf _ N _,w => leafWord N w
  | _,_,.active p _ _ G kids,w =>
      G.finiteOutput D b p w (fun t j β g=>words (kids t j β g) (G.work p w t))

noncomputable def legalWords : {p : ℕ}→{N : Net A}→Run D H p N→ℕ→Prop
  | _,_,.leaf _ _ _,_ => True
  | _,_,.active p _ _ G kids,w =>
      Legal b w G.poleBudget
        (numerator (D.coeff.comp D.base) w (fun i=>G.work p w i.1)
          (fun i=>G.work_row p w i.1)
          (G.jetWords D p w (fun t j β g=>words b (kids t j β g) (G.work p w t)))) ∧
      ∀t j β g,legalWords (kids t j β g) (G.work p w t)

theorem words_safe (inj : Function.Injective D.embed) (T : Run D H p N)
    (w : ℕ) (pw : p+1 ≤ w) :
    legalWords b T w ∧ down pw (words b T w)=NativeWords.reduce A (p+1) (contraction N) := by
  induction T generalizing w with
  | leaf p N _ =>
    refine ⟨True.intro,?_⟩
    change down pw (leafWord N w)=_
    rw [leafWord_reduce,down_reduce]
  | active p N _ G kids ih =>
    have child (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :=
      ih t j β g (G.work p w t) (G.work_nominal p w t)
    have node := G.finite_sound D b inj pw (fun t j β g=>words b (kids t j β g) (G.work p w t))
      (fun t j β g=>(child t j β g).2)
    exact ⟨⟨node.1,fun t j β g=>(child t j β g).1⟩,node.2⟩

theorem words_root (inj : Function.Injective D.embed) (T : Run D H p N) :
    legalWords b T (p+1) ∧ words b T (p+1)=NativeWords.reduce A (p+1) (contraction N) := by
  have h := words_safe b inj T (p+1) le_rfl
  refine ⟨h.1,?_⟩
  have id : down (A:=A) (le_refl (p+1))=RingHom.id (NativeWords.Word A (p+1)) := by
    apply RingHom.ext
    intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  simpa only [id,RingHom.id_apply] using h.2

#print axioms words_safe
#print axioms words_root

end Paper7.NativeShadow.Run
