import Paper7.RationalChargedNormalizeUnits
import Paper7.FinitePrecisionCommonCircuit

/-! The original finite-precision transfer statements with exactly the
number of executed binary arithmetic operations. Arbitrarily many input
and constant instructions are free. Both normalizations preserve the
successful unit tests on the same input, and the selected trace remains
an actual trace of the original control program. -/

namespace Paper7.RationalCharged

open scoped BigOperators
open MvPolynomial RadixGrid
open DivisionElimination (Output)

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

theorem unit_trace_binary_component {q n : ℕ} {T : Type*} [Fintype T]
    (hq : 1 < q) (π : R) (hπ0 : π ≠ 0)
    (hπ : IsLocalRing.residue R π = 0)
    (hgen : ∀ z, IsLocalRing.residue R z = 0 → π ∣ z)
    (digit : Fin q → R) (h0 : digit (digitIndex q hq 0) = 0)
    (hsep : Function.Injective (fun r => IsLocalRing.residue R (digit r)))
    (b d k p : ℕ) (hb : 0 < b)
    (hp : b*d+k*d+factorialLoss q (Fintype.card T*d/q^k)+1 ≤ p)
    (tr : T → RationalCircuit.Trace (Fin n) R) (H : MvPolynomial (Fin n) R)
    (hH : (MvPolynomial.map (IsLocalRing.residue R) H).IsHomogeneous d)
    (sel : (Fin n → ℕ) → (Fin n → ℕ) → T)
    (actual : ∀ t, ∃ u v, (∀ i, u i < q^k) ∧
      (∑ i, v i) ≤ Fintype.card T*d/q^k ∧ sel u v = t)
    (works : ∀ u v, (∀ i, u i < q^k) → (∑ i, v i) ≤ Fintype.card T*d/q^k →
      let x (i : Fin n) := π^b*(node q hq π digit (u i)+π^k*node q hq π digit (v i))
      UnitCircuit.run (finiteProjection π p) (tr (sel u v)) x =
        some (finiteProjection π p (eval x H))) :
    ∃ t u v, (∀ i, u i < q^k) ∧ (∑ i, v i) ≤ Fintype.card T*d/q^k ∧
      sel u v = t ∧ ∃ Q : Output (Fin n) (IsLocalRing.ResidueField R),
      Q.length ≤ 12 * Normalize.cost (tr t).program + 7 ∧
      homogeneousComponent d (Q.body.formal.values X Q.port) =
        MvPolynomial.map (IsLocalRing.residue R) H := by
  let normalized (t : T) := (Normalize.trace (tr t)).compiled
  have preserved : ∀ u v, (∀ i, u i < q^k) →
      (∑ i, v i) ≤ Fintype.card T*d/q^k →
      let x (i : Fin n) := π^b*(node q hq π digit (u i)+π^k*node q hq π digit (v i))
      UnitCircuit.run (finiteProjection π p) (normalized (sel u v)) x =
        some (finiteProjection π p (eval x H)) := by
    intro u v hu hv
    exact Units.compiled_run _ _ _ _ (Normalize.successful _ _ _ _ (works u v hu hv))
  obtain ⟨t,u,v,hu,hv,hs,Q,hcost,hvalue⟩ :=
    RadixGrid.unit_trace_component hq π hπ0 hπ hgen digit h0 hsep
      b d k p hb hp normalized H hH sel actual preserved
  refine ⟨t,u,v,hu,hv,hs,Q,?_,hvalue⟩
  dsimp only [normalized] at hcost
  rw [Trace.compiled_cost,Normalize.trace_cost] at hcost
  omega

theorem low_control_binary_component {n q : ℕ} {B : Type*} (hq : 1 < q)
    (π : R) (hπ0 : π ≠ 0) (hπ : IsLocalRing.residue R π = 0)
    (hgen : ∀ z, IsLocalRing.residue R z = 0 → π ∣ z)
    (digit : Fin q → R) (h0 : digit (digitIndex q hq 0) = 0)
    (hsep : Function.Injective (fun r => IsLocalRing.residue R (digit r)))
    (b d p : ℕ) (hb : 0 < b) (hbp : b ≤ p)
    (hp : b*d+factorialLoss q d+1 ≤ p)
    (H : MvPolynomial (Fin n) R)
    (hH : (MvPolynomial.map (IsLocalRing.residue R) H).IsHomogeneous d)
    (code : LowControl.Code (Fin n) R (R ⧸ Ideal.span ({π^b} : Set R)) B 0)
    (works : ∀ v : Fin n → ℕ, (∑ i, v i) ≤ d →
      let x (i : Fin n) := π^b*node q hq π digit (v i)
      ∃ t, LowControl.run (finiteProjection π p) (LowControl.lowerProjection π b p hbp) x code =
        some (t,finiteProjection π p (eval x H))) :
    ∃ t, LowControl.run (finiteProjection π p) (LowControl.lowerProjection π b p hbp)
        (fun _ => 0) code = some (t,finiteProjection π p (eval (fun _ => 0) H)) ∧
      ∃ Q : Output (Fin n) (IsLocalRing.ResidueField R),
        Q.length ≤ 12 * Normalize.cost t.program + 7 ∧
        homogeneousComponent d (Q.body.formal.values X Q.port) =
          MvPolynomial.map (IsLocalRing.residue R) H := by
  classical
  let φ := finiteProjection π p
  let ψ := LowControl.lowerProjection π b p hbp
  let x (v : Fin n → ℕ) (i : Fin n) := π^b*node q hq π digit (v i)
  obtain ⟨t,ht⟩ := works (fun _ => 0) (by simp)
  have ht0 : LowControl.run φ ψ (fun _ => 0) code =
      some (t,φ (eval (fun _ => 0) H)) := by simpa [node] using ht
  have hh : ψ (φ (π^b)) = 0 := by
    change Ideal.Quotient.mk (Ideal.span ({π^b} : Set R)) (π^b) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have common (v : Fin n → ℕ) (hv : (∑ i, v i) ≤ d) :
      UnitCircuit.run φ t (x v) = some (φ (eval (x v) H)) := by
    obtain ⟨s,hs⟩ := works v hv
    apply (LowControl.run_common φ ψ (x := fun _ => 0) (x' := x v) _ code t s _ _ ht0 hs).2
    funext i
    simp only [Function.comp_apply,x,map_zero,map_mul,hh,zero_mul]
  have node0 : node q hq π digit 0 = 0 := by simp [node]
  let tr (_ : Unit) := t
  let select (_ _ : Fin n → ℕ) := ()
  have active (z : Unit) : ∃ u v : Fin n → ℕ, (∀ i, u i < q^0) ∧
      (∑ i, v i) ≤ Fintype.card Unit*d/q^0 ∧ select u v = z :=
    ⟨fun _ => 0,fun _ => 0,by simp,by simp,Subsingleton.elim _ _⟩
  obtain ⟨z,_,_,_,_,_,Q,hcost,hvalue⟩ := unit_trace_binary_component
    hq π hπ0 hπ hgen digit h0 hsep b d 0 p hb
    (by simpa using hp) tr H hH select active (by
      intro u v hu hv
      have hu0 : u = fun _ => 0 := by funext i; have hi := hu i; simpa using hi
      subst u
      simpa only [tr,select,node0,pow_zero,one_mul,zero_add,x,φ]
        using common v (by simpa using hv))
  exact ⟨t,ht0,Q,hcost,hvalue⟩

end Paper7.RationalCharged

#print axioms Paper7.RationalCharged.unit_trace_binary_component
#print axioms Paper7.RationalCharged.low_control_binary_component
