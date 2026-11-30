import Paper7.AlgebraNativePublicCNFLocal
import Paper7.AlgebraNativePublicPermissions
import Paper7.AlgebraPermissionCloneLocal

/-! Each actual public native child on the original Hamiltonian family
reads precisely the positive permission units owned by its physical group. -/
namespace Paper7.NativePublicPinLocal
open NativeNetwork NativeShadow NativeShadow.Frozen NativePublicFamily
open DefinitionalCNF CNFCloning HCPermissions CopyCuts OrdinaryPermissions FixedClause
open scoped BigOperators Classical

variable {S B R : Type} [CommRing S] [CommRing B] [CommRing R] [Algebra ℚ R]
  [Algebra TruncatedProbeMenu.Base B] {I : Type} [Fintype I] {n K : ℕ}
  (D : Order S B R) (root : Fin n)
  (seed : HCPermissions.P (K:=K) (HCSwitch.loopless n) → Bool)
  (G : Frozen S (NativeSigns.net (A:=B) (NativePublicPermissions.formula root seed)))
  (b : Module.Basis I TruncatedProbeMenu.Base B)

noncomputable def owner (t : G.Point) (e : Port n K) : Fin 64 :=
  (G.views t).rg (.inr (PhysicalCells.inPos root seed e).1)

omit [Algebra TruncatedProbeMenu.Base B] in
theorem signs_local (x y : Port n K → Bool) (t : G.Point) (g : Fin 64)
    (same : ∀ e, owner root seed G t e=g → x e=y e)
    (p : Position (NativePublicPermissions.formula root seed))
    (owned : NativePublicCNFLocal.owner (NativePublicPermissions.formula root seed) G t p=g) :
    NativePublicPermissions.signs root seed x p=NativePublicPermissions.signs root seed y p := by
  apply PermissionCloneLocal.cloned_equal (HamiltonianPorts.formula (HCSwitch.loopless n) root)
    (mark (HCSwitch.loopless n) root) wanted (bits (fun _=>true) (fun _ _=>true))
    (atPos (template (HCSwitch.loopless n) root) seed)
    (fun c => (G.views t).rg (.inr c)) g
    (bits (fun _=>true) (fun e j => x (e,j)))
    (bits (fun _=>true) (fun e j => y (e,j)))
    (NativePublicPermissions.signs root seed x) (NativePublicPermissions.signs root seed y)
    (NativePublicPermissions.original_formula root seed x)
    (NativePublicPermissions.original_formula root seed y) _ p owned
  intro i hi
  rcases i with e|e
  · rfl
  · exact same e hi

theorem factor_local (x y : Port n K → Bool) (p : ℕ) (t : G.Point) (j : G.Probe)
    (β : G.Choice p t) (g : Fin 64)
    (same : ∀ e, owner root seed G t e=g → x e=y e) :
    NativePublicPermissions.factor D root seed G b p t j β g x =
      NativePublicPermissions.factor D root seed G b p t j β g y :=
  NativePublicCNFLocal.factor_local D (NativePublicPermissions.formula root seed) G b
    (NativePublicPermissions.signs root seed x) (NativePublicPermissions.signs root seed y)
    p t j β g (signs_local root seed G x y t g same)

noncomputable def fill (t : G.Point) (g : Fin 64)
    (x : {e : Port n K // owner root seed G t e=g} → Bool) : Port n K → Bool :=
  fun e => if h : owner root seed G t e=g then x ⟨e,h⟩ else false

noncomputable def localFactor (p : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice p t)
    (g : Fin 64) (x : {e : Port n K // owner root seed G t e=g} → Bool) : R :=
  D.embed (NativePublicPermissions.factor D root seed G b p t j β g (fill root seed G t g x))

theorem reads_group (p : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice p t)
    (g : Fin 64) (x : Port n K → Bool) :
    localFactor D root seed G b p t j β g (fun e => x e.val) =
      D.embed (NativePublicPermissions.factor D root seed G b p t j β g x) := by
  apply congrArg D.embed
  apply factor_local D root seed G b _ x p t j β g
  intro e h
  simp only [fill,dif_pos h]

theorem original_expansion (p : ℕ) (x : Port n K → Bool) :
    D.embed (NativePublicPermissions.terminal D root seed G b p x) =
      ∑ t : G.Point, ∑ j : G.Probe, ∑ β : G.Choice p t,
        NativePublicFamily.weight D G t j *
          ∏ g : Fin 64, localFactor D root seed G b p t j β g (fun e => x e.val) := by
  simp only [reads_group]
  exact NativePublicPermissions.expanded D root seed G b p x

#print axioms signs_local
#print axioms factor_local
#print axioms reads_group
#print axioms original_expansion
end Paper7.NativePublicPinLocal
