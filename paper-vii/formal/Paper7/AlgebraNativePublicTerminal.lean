import Paper7.AlgebraFrozenOrigin

/-! The actual public Lagrange/Hermite row of a frozen native root,
evaluated on canonical basis-coordinate lifts of every actual child
word. Its whole value is integral and has the original root residue.
Neither assertion is imposed as a terminal hypothesis. -/
namespace Paper7.NativePublicTerminal
open NativeNetwork NativeShadow NativeShadow.Frozen NativeWords NativeMesh NativeBudget
open NativePackets NativeProbes NativeCongruence Polynomial Finset
open scoped Polynomial BigOperators Classical

variable {S A R : Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]
  [Algebra TruncatedProbeMenu.Base A] {I : Type} [Fintype I] {N : Net A}
  (D : Order S A R) (G : Frozen S N) (b : Module.Basis I TruncatedProbeMenu.Base A)

noncomputable def lift (p : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) : A :=
  NativeWords.least b (G.index p t+1)
    (NativeWords.reduce A (G.index p t+1) (contraction (child D G p t j β g)))

theorem lift_word (p : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
    NativeWords.reduce A (G.index p t+1) (lift D G b p t j β g) =
      NativeWords.reduce A (G.index p t+1) (contraction (child D G p t j β g)) :=
  NativeWords.least_correct b _ _

theorem lift_close (p : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
    Close D.embed (G.index p t+1) (D.embed (lift D G b p t j β g))
      (D.embed (contraction (child D G p t j β g))) :=
  NativeWords.close_of_same D.embed _ _ _ (lift_word D G b p t j β g)

noncomputable def row (p : ℕ) : R :=
  assemble D G p (fun t j β g => D.embed (lift D G b p t j β g))

theorem close (p : ℕ) : Close D.embed (p+1) (row D G b p) (D.embed (contraction N)) :=
  assemble_sound D G p _ (lift_close D G b p)

noncomputable def integral (p : ℕ) : A :=
  contraction N + (2:A)^(p+1) * (close D G b p).choose

theorem integral_eq (p : ℕ) : D.embed (integral D G b p) = row D G b p := by
  rw [integral,map_add,map_mul,map_pow,map_ofNat]
  exact (close D G b p).choose_spec.symm

theorem integral_word (p : ℕ) :
    NativeWords.reduce A (p+1) (integral D G b p) = NativeWords.reduce A (p+1) (contraction N) := by
  rw [integral,map_add,map_mul,map_pow,map_ofNat,NativeWords.two_zero,zero_mul,add_zero]

theorem integral_residue {F : Type} [CommRing F] (ψ : A →+* F) (two : (2:F)=0) (p : ℕ) :
    ψ (integral D G b p) = ψ (contraction N) := by
  simp only [integral,map_add,map_mul,map_pow,map_ofNat,two,pow_succ,zero_mul,mul_zero,add_zero]

noncomputable def coefficient (t : G.Point) (j : G.Probe) : R :=
  ∑ h : Fin (count (height (wires G.F.P) G.u) t),
    algebraMap ℚ R (NativeHermite.weight value distinct (count (height (wires G.F.P) G.u)) t h /
      (period G.a)^h.val) *
      (NativeProbes.basis (D.embed ∘ D.coeff ∘ G.probes t) j).coeff h.val

theorem expanded (p : ℕ) : row D G b p =
    ∑ t : G.Point, ∑ j : G.Probe, ∑ β : G.Choice p t,
      coefficient D G t j * ∏ g : Fin 64, D.embed (lift D G b p t j β g) := by
  unfold row assemble NativeHermite.recover NativeProbes.retain NativeProbes.interpolate
  simp only [finset_sum_coeff,coeff_C_mul,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro β _
  unfold coefficient
  rw [sum_mul]
  apply sum_congr rfl
  intro h _
  ring

#print axioms lift_word
#print axioms close
#print axioms integral_eq
#print axioms integral_word
#print axioms integral_residue
#print axioms expanded
end Paper7.NativePublicTerminal
