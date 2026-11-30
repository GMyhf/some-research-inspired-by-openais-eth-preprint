import Paper7.AlgebraNativePublicCNF
import Paper7.AlgebraPhysicalCells

/-! The integral public terminal on the actual replicated, occurrence-
cloned Hamiltonian permission family. Each input is a repainting of one
fixed physical clause template; the Lagrange/Hermite coefficients and
native address sets are fixed before the permission bits are supplied. -/
namespace Paper7.NativePublicPermissions
open NativeNetwork NativeShadow NativeShadow.Frozen NativePublicFamily
open DefinitionalCNF CNFCloning HCPermissions CopyCuts OrdinaryPermissions
open scoped BigOperators Classical

variable {S B R : Type} [CommRing S] [CommRing B] [CommRing R] [Algebra ℚ R]
  [Algebra TruncatedProbeMenu.Base B] {I : Type} [Fintype I] {n K : ℕ}
  (D : Order S B R) (root : Fin n)
  (seed : HCPermissions.P (K:=K) (HCSwitch.loopless n) → Bool)

noncomputable abbrev formula := immutable (HCSwitch.loopless n) root seed

noncomputable def signs (x : Port n K → Bool) : FixedClause.Signs (formula root seed) :=
  (FixedClause.repaint_mem (formula root seed)
    (immutable (HCSwitch.loopless n) root (bits (fun _ => true) (fun e j => x (e,j))))
    (HCPermissions.invariant (HCSwitch.loopless n) root seed _)).choose

theorem original_formula (x : Port n K → Bool) :
    FixedClause.repaint (formula root seed) (signs root seed x) =
      immutable (HCSwitch.loopless n) root (bits (fun _ => true) (fun e j => x (e,j))) :=
  (FixedClause.repaint_mem (formula root seed)
    (immutable (HCSwitch.loopless n) root (bits (fun _ => true) (fun e j => x (e,j))))
    (HCPermissions.invariant (HCSwitch.loopless n) root seed _)).choose_spec

variable (G : Frozen S (NativeSigns.net (A:=B) (formula root seed)))
  (b : Module.Basis I TruncatedProbeMenu.Base B)

noncomputable def terminal (p : ℕ) (x : Port n K → Bool) : B :=
  NativePublicCNF.terminal D (formula root seed) G b p (signs root seed x)

noncomputable def factor (p : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice p t)
    (g : Fin 64) (x : Port n K → Bool) : B :=
  NativePublicCNF.factor D (formula root seed) G b p t j β g (signs root seed x)

theorem expanded (p : ℕ) (x : Port n K → Bool) :
    D.embed (terminal D root seed G b p x) =
      ∑ t : G.Point, ∑ j : G.Probe, ∑ β : G.Choice p t,
        NativePublicFamily.weight D G t j * ∏ g : Fin 64, D.embed (factor D root seed G b p t j β g x) :=
  NativePublicCNF.expanded D (formula root seed) G b p (signs root seed x)

theorem original_word (p : ℕ) (x : Port n K → Bool) :
    NativeWords.reduce B (p+1) (terminal D root seed G b p x) =
      (countCNF root x : NativeWords.Word B (p+1)) := by
  have h := NativePublicCNF.original_word D (formula root seed) G b p (signs root seed x)
  rw [original_formula] at h
  exact h

theorem original_residue {H : Type} [CommRing H] (ψ : B →+* H) (two : (2:H)=0)
    (p : ℕ) (x : Port n K → Bool) :
    ψ (terminal D root seed G b p x) = (countCNF root x : H) := by
  have h := NativePublicCNF.original_residue D (formula root seed) G b ψ two p (signs root seed x)
  rw [original_formula] at h
  exact h

#print axioms original_formula
#print axioms expanded
#print axioms original_word
#print axioms original_residue
end Paper7.NativePublicPermissions
