import Paper7.AlgebraNativePrintedParameters

/-! The exact quotient-phase depth follows from the original physical
child edge counts and the original square-root logarithmic threshold. -/

namespace Paper7.NativeShadow

open NativeNetwork NativePrinted
attribute [local instance] Classical.propDecidable

variable {S A R : Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]

namespace Frozen

variable {N : Net A} (D : Order S A R) (G : Frozen S N)

theorem child_eighth (p : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
    8*Fintype.card (G.child D p t j β g).E < Fintype.card N.E := by
  have positive := G.positive
  rw [wire_count] at positive
  exact child_shrinks G.F (G.views t) (G.padding t) positive g

end Frozen

namespace Run

variable {D : Order S A R} {H p : ℕ} {N : Net A}

theorem quotientDepth_edges (T : Run D H p N) : quotientDepth T ≤ Fintype.card N.E := by
  induction T with
  | leaf => exact Nat.zero_le _
  | active p N on G kids ih =>
    change 1+G.childrenSup p (fun t j β g=>quotientDepth (kids t j β g)) ≤ Fintype.card N.E
    have h := G.childrenSup_le p (fun t j β g=>quotientDepth (kids t j β g))
      (Fintype.card N.E-1) (fun t j β g=>
        (ih t j β g).trans (Nat.le_sub_one_of_lt (G.smaller D p t j β g)))
    omega

theorem quotientDepth_bound (T : Run D H p N) (d : ℕ)
    (bound : Fintype.card N.E ≤ 8^d*H) : quotientDepth T ≤ d := by
  induction T generalizing d with
  | leaf => exact Nat.zero_le _
  | active p N on G kids ih =>
    cases d with
    | zero => simp only [pow_zero,one_mul] at bound;omega
    | succ d =>
      have child (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
          quotientDepth (kids t j β g) ≤ d := by
        apply ih t j β g d
        have h := G.child_eighth D p t j β g
        rw [pow_succ] at bound
        nlinarith
      change 1+G.childrenSup p (fun t j β g=>quotientDepth (kids t j β g)) ≤ d+1
      have h := G.childrenSup_le p _ d child
      omega

theorem printed_quotientDepth {s C lam : ℕ} (positive : 0<lam)
    (T : Run D (leafThreshold s lam) p N) (size : Fintype.card N.E ≤ C*s) :
    quotientDepth T ≤ (2*Nat.clog 2 C+Nat.clog 2 lam+5)/6 :=
  quotientDepth_bound T (depthCeiling C lam) (size.trans (depth_threshold positive C s))

#print axioms quotientDepth_edges
#print axioms printed_quotientDepth

end Run
end Paper7.NativeShadow
