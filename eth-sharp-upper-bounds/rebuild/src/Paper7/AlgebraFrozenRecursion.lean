import Paper7.AlgebraFrozenOrigin

/-! The complete literal finite Appendix D recursion, rationally lifted
with the immutable representatives chosen when its actual numeric
packets were created. -/

namespace Paper7.NativeShadow

open NativeNetwork NativeCongruence
attribute [local instance] Classical.propDecidable

variable {S A R:Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]

inductive Run (D:Order S A R) (H:ℕ) : ℕ→Net A→Type 1
| leaf (p:ℕ) (N:Net A) (small:Fintype.card N.E≤H) : Run D H p N
| active (p:ℕ) (N:Net A) (on:H<Fintype.card N.E) (G:Frozen S N)
    (kids:(t:G.Point)→(j:G.Probe)→(β:G.Choice p t)→(g:Fin 64)→Run D H (G.index p t) (G.child D p t j β g)) :
    Run D H p N

namespace Run

variable {D:Order S A R} {H p:ℕ} {N:Net A}

noncomputable def execute : {p:ℕ}→{N:Net A}→Run D H p N→R
  | _,_,.leaf _ N _ => D.embed (contraction N)
  | _,_,.active p _ _ G kids => G.assemble D p (fun t j β g=>execute (kids t j β g))

theorem sound (T:Run D H p N) : Close D.embed (p+1) T.execute (D.embed (contraction N)) := by
  induction T with
  | leaf => exact NativeCongruence.refl _ _ _
  | active p N _ G kids ih =>exact G.assemble_sound D p _ ih

theorem integral (T:Run D H p N) : T.execute∈D.embed.range := NativeCongruence.integral _ T.sound

noncomputable def fromChoices (D:Order S A R) (H:ℕ)
    (choose:∀(_p:ℕ)(N:Net A),H<Fintype.card N.E→Frozen S N) (p:ℕ) (N:Net A) : Run D H p N :=
  if h:Fintype.card N.E≤H then .leaf p N h else
    let G:=choose p N (by omega)
    .active p N (by omega) G (fun t j β g=>fromChoices D H choose (G.index p t) (G.child D p t j β g))
termination_by Fintype.card N.E
decreasing_by apply Frozen.smaller

theorem full_shadow (D:Order S A R) (H:ℕ) (choose:∀(_p:ℕ)(N:Net A),H<Fintype.card N.E→Frozen S N)
    (p:ℕ) (N:Net A) :
    ∃e:A,(fromChoices D H choose p N).execute-D.embed (contraction N)=(2:R)^(p+1)*D.embed e := by
  obtain ⟨e,he⟩:=sound (fromChoices D H choose p N)
  exact ⟨e,by rw [he];ring⟩

#print axioms sound
#print axioms integral
#print axioms fromChoices
#print axioms full_shadow

end Run
end Paper7.NativeShadow
