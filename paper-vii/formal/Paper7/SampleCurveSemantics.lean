import Paper7.SampleCurveInterpolation
import Mathlib.RingTheory.Adjoin.Polynomial

/-! Terminal exponents on an actual list of scalar measurements are equivalent to
localized polynomial numerators on those same inputs. -/

namespace Paper7.SampleCurve

open Finset Polynomial
open TruncatedProbeMenu (Base reduce)
open FinitePrecision PromisePrecision

def raw (S : Finset ℕ) : Unit → S → ℤ := fun _ x => (x.val:ℤ)

theorem eval_order (S : Finset ℕ) (v : S → Base) :
    v ∈ evaluationOrder (raw S) ↔ ∃ P : Polynomial Base, ∀x:S, P.eval (x.val:Base) = v x := by
  classical
  let z (x:S) : Base := (x.val:Base)
  have e : Set.range (fun i : Unit => fun x:S => (raw S i x : Base)) = {z} := by
    ext w
    simp [raw,z]
  rw [evaluationOrder,e,Algebra.adjoin_singleton_eq_range_aeval,AlgHom.mem_range]
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨P,fun x => (Polynomial.aeval_pi_apply₂ (x:=z) (p:=P) x).symm⟩
  · rintro ⟨P,hP⟩
    exact ⟨P,funext fun x => (Polynomial.aeval_pi_apply₂ (x:=z) (p:=P) x).trans (hP x)⟩

theorem terminal_numerator (S : Finset ℕ) (p a : ℕ) (f : S → Word p) :
    Terminal (raw S) [] p a f ↔ ∃ (P : Polynomial Base) (v : S → Base),
      (∀x:S, P.eval (x.val:Base) = 2^a * v x) ∧ ∀x:S, reduce p (v x)=f x := by
  rw [promise_terminal_iff]
  constructor
  · rintro ⟨v,hv,hf⟩
    obtain ⟨P,hP⟩ := (eval_order S (scale a v)).1 hv
    exact ⟨P,v,hP,hf⟩
  · rintro ⟨P,v,hP,hf⟩
    exact ⟨v,(eval_order S (scale a v)).2 ⟨P,hP⟩,hf⟩

def values (S : Finset ℕ) (p m : ℕ) (x:S) : Word p := (x.val.choose m : Word p)

/-- Finite precision is arbitrary. The interpolant is already an exact
identity at the selected measurements. -/
theorem upper (S : Finset ℕ) (p m : ℕ) :
    Terminal (raw S) [] p (price m m (S.card-1)) (values S p m) := by
  obtain ⟨P,hP⟩ := interpolate m (S.card-1) S 0 m (by omega) (fun _ _ => Nat.zero_le _) le_rfl
  apply (terminal_numerator ..).2
  refine ⟨P,fun x => (x.val.choose m:Base),fun x => ?_,fun x => ?_⟩
  · simpa only [Nat.sub_zero] using hP x.val x.property
  · exact map_natCast _ _

theorem restrict {S T : Finset ℕ} (h : S ⊆ T) {p a : ℕ} {f : ℕ → Word p}
    (ht : Terminal (raw T) [] p a fun x => f x.val) :
    Terminal (raw S) [] p a fun x => f x.val := by
  obtain ⟨P,v,hP,hv⟩ := (terminal_numerator ..).mp ht
  let inc (x:S) : T := ⟨x.val,h x.property⟩
  exact (terminal_numerator ..).mpr ⟨P,fun x => v (inc x),fun x => hP (inc x),fun x => hv (inc x)⟩

#print axioms terminal_numerator
#print axioms upper

end Paper7.SampleCurve
