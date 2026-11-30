import Paper7.ExternalBalancedReverse
import Paper7.AlgebraBalancedFactors

/-! Build the reverse-pass tape directly from the original arithmetic DAG.
A product follows its larger child, breaking ties to the left, retaining the
other child's actual homogeneous component as the multiplier. -/

noncomputable section

namespace Paper7.BalancedFactors.Profiles.Gates

open Finset MvPolynomial SharedCircuit Reverse
open scoped BigOperators Classical

variable {I G K : Type} [Field K]

abbrev High (d : ℕ) := {k : Fin (d+1) // 2*d < 3*k.val}
abbrev Grade (d : ℕ) := mid d ⊕ High d

def degree {d : ℕ} : Grade d → ℕ := Sum.elim (fun j => j.val.val) (fun j => j.val.val)

def pack (d k : ℕ) (bound : k ≤ d) (large : d < 3*k) : Grade d :=
  if stop : 3*k ≤ 2*d then .inl ⟨⟨k,by omega⟩,large,stop⟩
  else .inr ⟨⟨k,by omega⟩,by change 2*d < 3*k; omega⟩

@[simp] theorem degree_pack (d k : ℕ) (bound : k ≤ d) (large : d < 3*k) :
    degree (pack d k bound large) = k := by simp only [pack]; split <;> rfl

def vec {d n : ℕ} (old : Fin n → Poly G K) (z : Fin n × Grade d) :=
  homogeneousComponent (degree z.2) (old z.1)

def productRow {d n : ℕ} (old : Fin n → Poly G K) (i j : Fin n) (k : High d)
    (t : antidiagonal k.val.val) : Rows (Grade d) (Poly G K) n := by
  have sides := mem_antidiagonal.mp t.property
  have hi := k.property
  have bound := k.val.isLt
  exact if h : t.val.2 ≤ t.val.1 then
    Pi.single (i,pack d t.val.1 (by omega) (by omega)) (homogeneousComponent t.val.2 (old j))
  else Pi.single (j,pack d t.val.2 (by omega) (by omega)) (homogeneousComponent t.val.1 (old i))

theorem productRow_value {d n : ℕ} (old : Fin n → Poly G K) (i j : Fin n) (k : High d)
    (t : antidiagonal k.val.val) : form (vec (d := d) old) (productRow old i j k t) =
      homogeneousComponent t.val.1 (old i) * homogeneousComponent t.val.2 (old j) := by
  unfold productRow
  split <;> rw [form_point] <;> simp [vec,mul_comm]

def route {d n : ℕ} (old : Fin n → Poly G K) (k : High d) :
    ArithGate I K n → Rows (Grade d) (Poly G K) n
  | .input _ | .constant _ => 0
  | .add i j => Pi.single (i,Sum.inr k) 1 + Pi.single (j,Sum.inr k) 1
  | .sub i j => Pi.single (i,Sum.inr k) 1 - Pi.single (j,Sum.inr k) 1
  | .oneMinus i => -Pi.single (i,Sum.inr k) 1
  | .mul i j => ∑ t : antidiagonal k.val.val, productRow old i j k t

theorem route_value {d n : ℕ} (hd : 2 ≤ d) (old : Fin n → Poly G K) (x : I → Poly G K)
    (hx : ∀ a, (x a).totalDegree ≤ 1) (g : ArithGate I K n) (k : High d) :
    homogeneousComponent k.val.val (ArithGate.interpret x (g.mapConstants C) old) =
      form (vec old) (route old k g) := by
  have large : 1 < k.val.val := by have hk := k.property; omega
  cases g with
  | input a => exact (homogeneousComponent_eq_zero _ _ ((hx a).trans_lt large)).trans (map_zero _).symm
  | constant a =>
    have deg : (C a : Poly G K).totalDegree < k.val.val := by rw [totalDegree_C]; omega
    exact (homogeneousComponent_eq_zero _ _ deg).trans (map_zero _).symm
  | add i j => simp only [ArithGate.mapConstants,ArithGate.interpret,route,map_add,form_point,mul_one,vec,degree,Sum.elim_inr]
  | sub i j => simp only [ArithGate.mapConstants,ArithGate.interpret,route,map_sub,form_point,mul_one,vec,degree,Sum.elim_inr]
  | oneMinus i =>
    simp only [ArithGate.mapConstants,ArithGate.interpret,route,map_sub,map_neg,form_point,mul_one,vec,degree,Sum.elim_inr]
    rw [homogeneousComponent_eq_zero _ _ (by rw [totalDegree_one]; omega),zero_sub]
  | mul i j =>
    rw [show ArithGate.interpret x ((ArithGate.mul i j : ArithGate I K n).mapConstants C) old = old i * old j from rfl,
      product_component,route,map_sum]
    exact ((sum_attach (antidiagonal k.val.val) _).symm).trans (sum_congr rfl fun t _ => (productRow_value old i j k t).symm)

def layer (d : ℕ) {n : ℕ} (p : SLP I K n) (x : I → Poly G K) (g : ArithGate I K n) :
    Layer (Grade d) (Poly G K) n where
  value j := homogeneousComponent (degree j) (ArithGate.interpret x (g.mapConstants C) (values p x))
  stop := Sum.elim (fun _ => true) (fun _ => false)
  transfer := Sum.elim (fun _ => 0) (fun j => route (values p x) j g)

def compile (d : ℕ) (x : I → Poly G K) : {n : ℕ} → SLP I K n → Tape (Grade d) (Poly G K) n
  | _,.empty => .empty
  | _,.push p g => .push (compile d x p) (layer d p x g)

theorem entries_compile (d : ℕ) (x : I → Poly G K) {n : ℕ} (p : SLP I K n) :
    entries (compile d x p) = vec (values p x) := by
  funext z
  rcases z with ⟨i,j⟩
  induction p with
  | empty => exact i.elim0
  | @push n p g ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i

theorem stops_high (d : ℕ) (x : I → Poly G K) {n : ℕ} (p : SLP I K n) (i : Fin n) (j : High d) :
    stops (compile d x p) (i,Sum.inr j) = false := by
  induction p with
  | empty => exact i.elim0
  | @push n p g ih => cases i using Fin.cases with | zero => rfl | succ i => exact ih i

theorem compile_valid (d : ℕ) (hd : 2 ≤ d) (x : I → Poly G K) (hx : ∀ i, (x i).totalDegree ≤ 1)
    {n : ℕ} (p : SLP I K n) : valid (compile d x p) := by
  induction p with
  | empty => trivial
  | push p g ih =>
    refine ⟨ih,?_⟩
    rintro (j|j)
    · rfl
    · change homogeneousComponent j.val.val (ArithGate.interpret x (g.mapConstants C) (values p x)) =
        form (entries (compile d x p)) (route (values p x) j g)
      rw [entries_compile]
      exact route_value hd _ x hx g j

#print axioms productRow_value
#print axioms route_value
#print axioms compile_valid

end Paper7.BalancedFactors.Profiles.Gates
