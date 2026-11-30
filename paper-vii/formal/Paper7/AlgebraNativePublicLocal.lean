import Paper7.AlgebraNativePublicFamily

/-! A canonical child lift depends only on the old vertex tables that
the actual frozen child retains. New packet entries and all public
geometry are fixed when the input is re-evaluated. -/
namespace Paper7.NativePublicLocal
open NativeNetwork NativeShadow NativeShadow.Frozen NativePublicTerminal
open NativePublicFamily Finset
open scoped BigOperators Classical

variable {S A B R : Type} [CommRing S] [CommRing B] [CommRing R] [Algebra ℚ R]
  [Algebra TruncatedProbeMenu.Base B] {I : Type} [Fintype I]
  {N : Net A} (D : Order S B R) (G : Frozen S N)
  (b : Module.Basis I TruncatedProbeMenu.Base B)

omit [Algebra TruncatedProbeMenu.Base B] in
theorem child_eq (f h : A → B) (p : ℕ) (t : G.Point) (j : G.Probe)
    (β : G.Choice p t) (g : Fin 64)
    (left : ∀ v, (G.views t).rg v=g → ∀ x, f (N.lval v x)=h (N.lval v x))
    (right : ∀ v, (G.views t).cg v=g → ∀ x, f (N.rval v x)=h (N.rval v x)) :
    contraction (child D (G.revalue f) p t j β g) =
      contraction (child D (G.revalue h) p t j β g) := by
  unfold contraction child NativeNetwork.attach
  apply sum_congr rfl
  intro x _
  apply congrArg₂ (·*·)
  · apply prod_congr rfl
    intro v _
    rcases v with v|v
    · exact left v.val v.property _
    · exact right v.val v.property _
  · rfl

theorem lift_eq (f h : A → B) (p : ℕ) (t : G.Point) (j : G.Probe)
    (β : G.Choice p t) (g : Fin 64)
    (left : ∀ v, (G.views t).rg v=g → ∀ x, f (N.lval v x)=h (N.lval v x))
    (right : ∀ v, (G.views t).cg v=g → ∀ x, f (N.rval v x)=h (N.rval v x)) :
    NativePublicTerminal.lift D (G.revalue f) b p t j β g =
      NativePublicTerminal.lift D (G.revalue h) b p t j β g := by
  unfold NativePublicTerminal.lift
  rw [child_eq D G f h p t j β g left right]
  rfl

#print axioms child_eq
#print axioms lift_eq
end Paper7.NativePublicLocal
