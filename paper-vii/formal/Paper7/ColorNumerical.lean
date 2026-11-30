import Paper7.ColorCloned
import Paper7.CNFRenumber

/-! Numerical table entries are compiled to bounded comparison witnesses.
The count is the original contraction, while witness multiplicities are
fully charged; the symbolic encoding remains a different interface. -/

namespace Paper7.ColorCNF

open ColorFlags ColorPrefix DefinitionalCNF
open scoped BigOperators Classical

variable {E V : Type} [Fintype E] [Fintype V]
variable (d : V → ℕ) (port : ∀ v, Fin (d v) → E) {q b : ℕ} (code : Fin q → Word b)

theorem numerical_bound (B : ℕ) (w : Raw d q → ℕ) (hw : ∀ t,w t<2^B) :
    (∑ α : E → Fin q, ∏ v, w ⟨v,fun i => α (port v i)⟩)≤
      q^Fintype.card E*2^(B*Fintype.card V) := by
  calc
    _≤∑ _α : E → Fin q, ∏ _v : V, 2^B := by
      apply Finset.sum_le_sum
      intro α _
      exact Finset.prod_le_prod' (fun v _ => (hw ⟨v,fun i => α (port v i)⟩).le)
    _=_ := by simp [← pow_mul]

theorem numerical_weights (B : ℕ) (hB : 0<B) (w : Raw d q → ℕ)
    (hw : ∀ t,w t<2^B) (v : Vars d port code) (z : Bool) :
    literalWeights d port code w v z<2^B := by
  have h1 : 1<2^B := one_lt_pow₀ (by decide) (Nat.ne_of_gt hB)
  unfold literalWeights WeightedInjection.weights
  split_ifs <;> first | exact hw _ | exact h1

theorem numerical_compiler (hc : Function.Injective code) (B : ℕ) (hB : 0<B)
    (w : Raw d q → ℕ) (hw : ∀ t,w t<2^B) :
    ∃ (n : ℕ) (p : SharedCircuit.Program
      (SharedCircuit.BoolGate (WeightedCNF.Input
        (fun _ : Fin (Fintype.card (Vars d port code)) => B))) n) (out : Fin n),
      n≤5*((formula d port code).map List.length).sum+3*(formula d port code).length+
        (46*B+14)*Fintype.card (Vars d port code)+4 ∧
      (withOutput p out).length≤3*n+1 ∧
      (∀ c∈withOutput p out,c.length≤3) ∧
      Nat.card {x : WeightedCNF.Input
        (fun _ : Fin (Fintype.card (Vars d port code)) => B) ⊕ Fin n → Bool //
        Holds (withOutput p out) x}=
        ∑ α : E → Fin q, ∏ v, w ⟨v,fun i => α (port v i)⟩ := by
  obtain ⟨n,p,out,hn,hc',hwidth,hval⟩ := CNFRenumber.natural_compiler
    (formula d port code) B (literalWeights d port code w)
      (numerical_weights d port code B hB w hw)
  refine ⟨n,p,out,by nlinarith,hc',hwidth,?_⟩
  rw [hval]
  convert weighted_polynomial d port code hc w using 1
  apply Finset.sum_congr
  · ext x; simp
  · intro x _; rfl

theorem literal_length_bound {I : Type} (F : CNF I) (hF : ∀ c∈F,c.length≤3) :
    (F.map List.length).sum≤3*F.length := by
  induction F with
  | nil => simp
  | cons c F ih =>
    have hc := hF c (by simp)
    have hh := ih (fun a ha => hF a (by simp [ha]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem numerical_price (q Δ B : ℕ) (hq : 0<q) (hd : ∀ v,d v≤Δ)
    (hends : ∑ v,d v=2*Fintype.card E) (n : ℕ)
    (hn : n≤5*((formula d port (colorCode q)).map List.length).sum+
      3*(formula d port (colorCode q)).length+
      (46*B+14)*Fintype.card (Vars d port (colorCode q))+4) :
    n≤1000*(Δ+1)*(B+1)*entries d q+4 := by
  obtain ⟨_,hv,hc⟩ := native_size d port q Δ hq hd hends
  have hl := literal_length_bound _ (formula_size d port (colorCode q)).2
  have hv' := Nat.mul_le_mul_left (46*B+14) hv
  nlinarith

#print axioms numerical_bound
#print axioms numerical_weights
#print axioms numerical_compiler
#print axioms numerical_price

end Paper7.ColorCNF
