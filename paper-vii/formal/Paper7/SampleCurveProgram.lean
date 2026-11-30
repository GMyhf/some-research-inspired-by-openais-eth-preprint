import Paper7.FinitePrecisionPromiseTerminal

/-! Integer numerator certificates for a phase-free program on any original
promise, without allowing tests of values at unmeasured points. -/

namespace Paper7.SampleCurve

open FinitePrecision PromisePrecision MvPolynomial
variable {I S : Type*}

def observed (r : I→S→ℤ) (w:ℕ) (P:MvPolynomial I ℤ) (x:S) : Word w :=
  (MvPolynomial.eval (fun i => r i x) P : ℤ)

theorem original_polynomial {r:I→S→ℤ} {L w f} (h:Program r L w f) (e:L=[]) :
    ∃P:MvPolynomial I ℤ, observed r w P=f := by
  classical
  induction h with
  | input w i => exact ⟨X i,funext fun x => by simp [observed]⟩
  | constant L w z => exact ⟨C z,funext fun x => by simp [observed]⟩
  | add _ _ ih jh =>
    obtain ⟨P,rfl⟩ := ih e
    obtain ⟨Q,rfl⟩ := jh e
    exact ⟨P+Q,funext fun x => by simp [observed]⟩
  | sub _ _ ih jh =>
    obtain ⟨P,rfl⟩ := ih e
    obtain ⟨Q,rfl⟩ := jh e
    exact ⟨P-Q,funext fun x => by simp [observed]⟩
  | mul _ _ ih jh =>
    obtain ⟨P,rfl⟩ := ih e
    obtain ⟨Q,rfl⟩ := jh e
    exact ⟨P*Q,funext fun x => by simp [observed]⟩
  | @reciprocal L w f g _ inv ih =>
    obtain ⟨P,rfl⟩ := ih e
    refine ⟨P^(Fintype.card (Word w)ˣ-1),funext fun x => ?_⟩
    simpa [observed] using unit_reciprocal_power (observed r w P x) (g x) (inv x)
  | project _ _ ih =>
    obtain ⟨P,rfl⟩ := ih e
    exact ⟨P,funext fun x => by simp [observed]⟩
  | keep => cases e
  | quotient => cases e

theorem original_numerator {r:I→S→ℤ} {p a:ℕ} (f:S→ℤ)
    (h : PromisePrecision.Terminal r [] p a fun x => (f x:Word p)) :
    ∃P:MvPolynomial I ℤ,∀x,MvPolynomial.eval (fun i => r i x) P ≡ 2^a*f x [ZMOD (2:ℤ)^(a+p)] := by
  obtain ⟨g,hg,hf⟩ := h
  obtain ⟨P,rfl⟩ := original_polynomial hg rfl
  refine ⟨P,fun x => ?_⟩
  have e := (wordShift_iff p a (f x) _).mp (hf x)
  have hcast := (ZMod.intCast_eq_intCast_iff ((observed r (a+p) P x).val:ℤ)
    (MvPolynomial.eval (fun i => r i x) P) (2^(a+p))).mp
    (by simp [observed])
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hcast
  exact hcast.symm.trans e

#print axioms original_numerator

end Paper7.SampleCurve
