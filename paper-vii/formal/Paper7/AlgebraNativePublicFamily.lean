import Paper7.AlgebraNativePublicTerminal
import Paper7.AlgebraNativeRevalue

/-! One common graph-only row for all inputs of a fixed physical native
root. Only original vertex values change with the input. Probe points,
packet data, finite address sets and all public scalar coefficients are
literally identical, and the integral terminal is constructed pointwise. -/
namespace Paper7.NativePublicFamily
open NativeNetwork NativeShadow NativeShadow.Frozen NativeWords NativeMesh NativeBudget
open NativePackets NativeProbes NativePublicTerminal Finset
open scoped BigOperators Classical

variable {S A B R X : Type} [CommRing S] [CommRing B] [CommRing R]
  [Algebra ℚ R] [Algebra TruncatedProbeMenu.Base B] {I : Type} [Fintype I]
  {N : Net A} (D : Order S B R) (G : Frozen S N)
  (b : Module.Basis I TruncatedProbeMenu.Base B)

omit [Algebra TruncatedProbeMenu.Base B] in
theorem public_coefficient (f g : A → B) (t : G.Point) (j : G.Probe) :
    coefficient D (G.revalue f) t j = coefficient D (G.revalue g) t j := rfl

noncomputable def weight (t : G.Point) (j : G.Probe) : R :=
  coefficient D (G.revalue (fun _ => 0)) t j

noncomputable def factor (inputs : X → A → B) (p : ℕ) (t : G.Point) (j : G.Probe)
    (β : G.Choice p t) (g : Fin 64) (x : X) : B :=
  NativePublicTerminal.lift D (G.revalue (inputs x)) b p t j β g

noncomputable def terminal (inputs : X → A → B) (p : ℕ) (x : X) : B :=
  NativePublicTerminal.integral D (G.revalue (inputs x)) b p

theorem original (inputs : X → A → B) (p : ℕ) :
    (∀ x, D.embed (terminal D G b inputs p x) =
      ∑ t : G.Point, ∑ j : G.Probe, ∑ β : G.Choice p t,
        weight D G t j * ∏ g : Fin 64, D.embed (factor D G b inputs p t j β g x)) ∧
    (∀ x, NativeWords.reduce B (p+1) (terminal D G b inputs p x) =
      NativeWords.reduce B (p+1) (contraction (NativeNetwork.revalue (inputs x) N))) ∧
    (∀ (F : Type) [CommRing F] (ψ : B →+* F), (2:F)=0 → ∀ x,
      ψ (terminal D G b inputs p x) = ψ (contraction (NativeNetwork.revalue (inputs x) N))) := by
  refine ⟨fun x => ?_,fun x => NativePublicTerminal.integral_word D (G.revalue (inputs x)) b p,
    fun _ _ ψ two x => NativePublicTerminal.integral_residue D (G.revalue (inputs x)) b ψ two p⟩
  rw [terminal,NativePublicTerminal.integral_eq,NativePublicTerminal.expanded]
  rfl

theorem actual_words (inputs : X → A → B) (p : ℕ) (t : G.Point) (j : G.Probe)
    (β : G.Choice p t) (g : Fin 64) (x : X) :
    NativeWords.reduce B (G.index p t+1) (factor D G b inputs p t j β g x) =
      NativeWords.reduce B (G.index p t+1)
        (contraction (child D (G.revalue (inputs x)) p t j β g)) :=
  NativePublicTerminal.lift_word D (G.revalue (inputs x)) b p t j β g

#print axioms public_coefficient
#print axioms original
#print axioms actual_words
end Paper7.NativePublicFamily
