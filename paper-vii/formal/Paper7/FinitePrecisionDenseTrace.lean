import Paper7.FinitePrecisionSlotCoefficient
import Paper7.FinitePrecisionSlotCircuit

/-! Successful executions of an actual common word-unit trace on the
dense graph tests yield an ordinary circuit with the exact independent
edge coefficients. Any price for that tensor applies with explicit costs. -/

namespace Paper7.ProductContraction

open TreeDescent FinitePrecision MvPolynomial
open scoped BigOperators

variable {E L U A : Type} [Fintype E] [Fintype L] [Fintype U] [Fintype A]
  [DecidableEq E] [DecidableEq L] [DecidableEq U] [DecidableEq A]

def denseInput (l : E→L) (u : E→U) (b : ℕ) (ρ : ∀v,Ports l v→A) (σ : ∀v,Ports u v→A)
    (s : (L⊕U)→Bool) (i : RawPair l u (Bool⊕A)) : ℤ :=
  2^b*(if s (blockOf l u i) then
    rawValue l u (fun v=>dense (ordinary (ρ v))) (fun v=>dense (ordinary (σ v))) i
    else rawValue l u (fun _=>dense (special false)) (fun _=>dense (special true)) i)

def DenseRuns (l : E→L) (u : E→U) (p b : ℕ) (t : RationalCircuit.Trace (RawPair l u (Bool⊕A)) ℤ) : Prop :=
  ∀ (ρ : ∀v,Ports l v→A) (σ : ∀v,Ports u v→A) (s : (L⊕U)→Bool),
    let x := denseInput l u b ρ σ s
    let φ := Int.castRingHom (Word p)
    UnitCircuit.run φ t x=some (φ (eval x (graphForm ℤ l u)))

private theorem denominator_at_zero {I : Type} (p b : ℕ) (hp : 1≤p) (hb : 0<b)
    (t : RationalCircuit.Trace I ℤ) (x : I→ℤ) (hx : ∀i,(2:ℤ)^b ∣ x i) (y : Word p)
    (run : UnitCircuit.run (Int.castRingHom (Word p)) t x=some y) :
    eval 0 (MvPolynomial.map (Int.castRingHom (ZMod 2)) (UnitCircuit.den t))=1 := by
  let φ := Int.castRingHom (Word p)
  let f := Int.castRingHom (ZMod 2)
  let red := ZMod.castHom (show 2∣2^p from (by simpa only [pow_one] using pow_dvd_pow (2:ℕ) hp)) (ZMod 2)
  have hmap : red.comp φ=f := Subsingleton.elim _ _
  have ho : IsUnit (f (eval x (UnitCircuit.den t))) := by
    rw [←hmap];exact (UnitCircuit.run_polynomials φ t x y run).1.map red
  have h2 : (2:ZMod 2)=0 := by decide
  have he : f.comp (eval x)=(eval (0 : I→ZMod 2)).comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro a;simp
    · intro i
      obtain ⟨k,hk⟩ := hx i
      simp [hk,h2,hb.ne']
  have hh : f (eval x (UnitCircuit.den t))=eval 0 (MvPolynomial.map f (UnitCircuit.den t)) :=
    DFunLike.congr_fun he _
  change eval 0 (MvPolynomial.map f (UnitCircuit.den t))=1
  rw [←hh]
  exact (show ∀z : ZMod 2,z≠0→z=1 by decide) _ ho.ne_zero

theorem extracted_coefficients (l : E→L) (u : E→U) (b p : ℕ) (hb : 0<b)
    (hp : b*(Fintype.card L+Fintype.card U)+1≤p)
    (hl : ∀v,Nonempty (Ports l v)) (hu : ∀v,Nonempty (Ports u v))
    (t : RationalCircuit.Trace (RawPair l u (Bool⊕A)) ℤ) (ok : DenseRuns l u p b t)
    (ρ : ∀v,Ports l v→A) (σ : ∀v,Ports u v→A) :
    coeff ((allBlocks (L⊕U)).embDomain (chosen l u ρ σ)) ((extractCircuit l u t).evalMap C X ())=
      if assignment l ρ=assignment u σ then 1 else 0 := by
  let φ := Int.castRingHom (Word p)
  let f := Int.castRingHom (ZMod 2)
  let Z : MvPolynomial (RawPair l u (Bool⊕A)) ℤ := graphForm ℤ l u
  let P := UnitCircuit.num t
  let V := UnitCircuit.den t
  let sample := denseInput l u b ρ σ
  have hc (s : (L⊕U)→Bool) : (2:ℤ)^p∣eval (sample s) P-eval (sample s) (Z*V) := by
    have hn := (UnitCircuit.run_polynomials φ t (sample s) (φ (eval (sample s) Z)) (ok ρ σ s)).2
    have hv : φ (eval (sample s) P)=φ (eval (sample s) (Z*V)) := by simpa [P,V] using hn
    have hdiv := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ (2^p)).mp hv).symm
    simpa using hdiv
  have h := dense_contrast_tensor l u b p hb hp hl hu ρ σ P V hc
  have hv := denominator_at_zero p b (by omega) hb t (sample (fun _=>false))
    (fun i=>dvd_mul_right _ _) _ (ok ρ σ (fun _=>false))
  rw [←ordinary_slot_coeff,extractCircuit_polynomial,subst_preserves_directions l u hl hu]
  simpa only [P,V,hv,mul_one] using h

theorem dense_trace_price (l : E→L) (u : E→U) (b p M : ℕ) (hb : 0<b)
    (hp : b*(Fintype.card L+Fintype.card U)+1≤p)
    (hl : ∀v,Nonempty (Ports l v)) (hu : ∀v,Nonempty (Ports u v))
    (price : ∀c : Circuit (ZMod 2) (RawPair l u A) Unit,
      (∀ (ρ : ∀v,Ports l v→A) (σ : ∀v,Ports u v→A),
        coeff ((allBlocks (L⊕U)).embDomain (chosen l u ρ σ)) (c.evalMap C X ())=
          if assignment l ρ=assignment u σ then 1 else 0)→M≤c.gates)
    (t : RationalCircuit.Trace (RawPair l u (Bool⊕A)) ℤ) (ok : DenseRuns l u p b t) :
    M≤liftWork l A+liftWork u A+8*t.length+2 := by
  exact (price _ (extracted_coefficients l u b p hb hp hl hu t ok)).trans (extractCircuit_cost l u t)

#print axioms extracted_coefficients
#print axioms dense_trace_price

end Paper7.ProductContraction
