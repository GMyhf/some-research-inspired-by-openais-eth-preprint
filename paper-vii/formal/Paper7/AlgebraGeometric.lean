import Paper7.AlgebraSmallBall
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The exact finite geometric-sum tail. Independence is finite product
counting over the actual set of input digits. Only the survival function
of one digit is used. It is enough to know it to the test precision. -/

namespace Paper7.SmallBall

open scoped BigOperators

def avg {X : Type*} [Fintype X] (f : X → ℚ) : ℚ := (∑ x, f x) / Fintype.card X

noncomputable def chance {X : Type*} [Fintype X] (P : X → Prop) : ℚ :=
  avg (fun x => (mark (P x) : ℚ))

theorem chance_mass {X : Type*} [Fintype X] (P : X → Prop) :
    chance P = (mass P : ℚ) / Fintype.card X := by simp [chance,avg,mass]

theorem avg_add {X : Type*} [Fintype X] (f g : X → ℚ) :
    avg (fun x => f x+g x) = avg f+avg g := by simp [avg,Finset.sum_add_distrib,add_div]

theorem avg_scale {X : Type*} [Fintype X] (u : ℚ) (f : X → ℚ) :
    avg (fun x => u*f x) = u*avg f := by rw [avg,avg,← Finset.mul_sum,mul_div_assoc]

theorem avg_const {X : Type*} [Fintype X] [Nonempty X] (v : ℚ) :
    avg (fun _ : X => v) = v := by
  simp [avg]

theorem avg_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℚ) :
    avg (fun x => f (e x)) = avg f := by rw [avg,avg,e.sum_comp,Fintype.card_congr e]

theorem avg_product {X Y : Type*} [Fintype X] [Fintype Y] (f : X × Y → ℚ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,← Finset.sum_mul,mul_inv_rev]
  ring

theorem avg_coordinate {S : Type*} [Fintype S] [Nonempty S] {m : ℕ}
    (p : Fin m) (f : S → ℚ) : avg (fun y : Fin m → S => f (y p)) = avg f := by
  cases m with
  | zero => exact p.elim0
  | succ m =>
    let e := Fin.insertNthEquiv (fun _ : Fin (m+1) => S) p
    rw [← avg_equiv e (fun y => f (y p)),avg_product]
    simp [e,avg_const]

private def pmf (u : ℚ) (n j : ℕ) : ℚ :=
  (n.choose j : ℚ)*(1-u)^j*u^(n-j)

private theorem pmf_zero (u : ℚ) (n : ℕ) : pmf u (n+1) 0 = u*pmf u n 0 := by
  simp [pmf,pow_succ,mul_comm]

private theorem pmf_succ (u : ℚ) (n j : ℕ) :
    pmf u (n+1) (j+1) = u*pmf u n (j+1)+(1-u)*pmf u n j := by
  rcases lt_trichotomy j n with h | rfl | h
  · have hk : n-j = n-(j+1)+1 := by omega
    simp only [pmf,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,pow_succ]
    rw [hk,pow_succ]
    ring
  · simp [pmf,pow_succ']
  · have ha : n+1 < j+1 := by omega
    have hb : n < j+1 := by omega
    simp [pmf,Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt ha,Nat.choose_eq_zero_of_lt hb]

private def cdf (u : ℚ) (n k : ℕ) : ℚ := ∑ j ∈ Finset.range k, pmf u n j

private theorem cdf_succ (u : ℚ) (n k : ℕ) :
    cdf u (n+1) (k+1) = u*cdf u n (k+1)+(1-u)*cdf u n k := by
  simp only [cdf,Finset.sum_range_succ' (fun j => pmf u (n+1) j),
    Finset.sum_range_succ' (fun j => pmf u n j),pmf_succ,pmf_zero,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

private theorem cdf_all (u : ℚ) (n : ℕ) : cdf u n (n+1) = 1 := by
  induction n with
  | zero => simp [cdf,pmf]
  | succ n ih =>
    have hh : cdf u n (n+1+1) = cdf u n (n+1) := by
      simp [cdf,Finset.sum_range_succ (n:=n+1),pmf]
    rw [cdf_succ,hh,ih]
    ring

/-- Finite closed form including the zero-threshold boundary. -/
def exactTail (u : ℚ) (d t : ℕ) : ℚ :=
  if t=0 then 1 else ∑ j ∈ Finset.range d,
    ((t+d-1).choose j : ℚ)*(1-u)^j*u^(t+d-1-j)

theorem exactTail_succ (u : ℚ) (d t : ℕ) :
    exactTail u (d+1) (t+1) = u*exactTail u (d+1) t + (1-u)*exactTail u d (t+1) := by
  have he (n k : ℕ) : exactTail u k (n+1) = cdf u (n+k) k := by
    have hh : n+1+k-1 = n+k := by omega
    simp [exactTail,cdf,pmf,hh]
  cases t with
  | zero =>
    rw [he,he]
    simp only [zero_add,exactTail,ite_true]
    rw [cdf_succ,cdf_all]
  | succ t =>
    rw [he,he,he,show t+1+(d+1) = (t+(d+1))+1 by omega,
      show t+1+d = t+(d+1) by omega,cdf_succ]

instance inputsNonempty (S : Type*) [Nonempty S] : (ms : List ℕ) → Nonempty (Inputs S ms)
  | [] => inferInstanceAs (Nonempty PUnit)
  | m::ms =>
    letI := inputsNonempty S ms
    inferInstanceAs (Nonempty ((Fin m → S) × Inputs S ms))

def pivotWeight {S : Type*} (v : S → ℕ) :
    (ms : List ℕ) → Indices ms → Inputs S ms → ℕ
  | [], _, _ => 0
  | _::ms, (i,j), (y,x) => v (y i)+pivotWeight v ms j x

private theorem shifted_law {S : Type*} [Fintype S] [Nonempty S]
    (u : ℚ) (v : S → ℕ) (T a w : ℕ) (ha : a+1 ≤ T)
    (hv : ∀ k ≤ T, chance (fun z => k ≤ v z) = u^k) :
    chance (fun z => a+1 ≤ v z+w) =
      u*chance (fun z => a ≤ v z+w)+(1-u)*(mark (a+1≤w) : ℚ) := by
  classical
  by_cases h : a+1 ≤ w
  · have h₁ (z : S) : a+1 ≤ v z+w := by omega
    have h₂ (z : S) : a ≤ v z+w := by omega
    simp [chance,h,h₁,h₂,mark,avg_const]
  · have hw : w ≤ a := by omega
    have h₁ (z : S) : a+1 ≤ v z+w ↔ a+1-w≤v z := by omega
    have h₂ (z : S) : a ≤ v z+w ↔ a-w≤v z := by omega
    simp only [h₁,h₂,hv _ (by omega : a+1-w≤T),hv _ (by omega : a-w≤T)]
    rw [show a+1-w = a-w+1 by omega,pow_succ]
    simp [mark,h,mul_comm]

/-- Exact law for independent pivot digits, with arbitrary numbers of
unused coordinates in each positive-sized slot. -/
theorem pivot_geometric_tail {S : Type*} [Fintype S] [Nonempty S]
    (u : ℚ) (v : S → ℕ) (T : ℕ) (hv : ∀ k ≤ T, chance (fun z => k ≤ v z) = u^k)
    (ms : List ℕ) (p : Indices ms) (a : ℕ) (ha : a ≤ T) :
    chance (fun x => a ≤ pivotWeight v ms p x) = exactTail u ms.length a := by
  classical
  induction ms generalizing a with
  | nil =>
    cases a <;> simp [chance,pivotWeight,mark,avg_const,exactTail]
  | cons m ms ih =>
    rcases p with ⟨i,j⟩
    induction a with
    | zero => simp [chance,mark,avg_const,exactTail]
    | succ a ia =>
      have ha0 : a ≤ T := by omega
      let w := pivotWeight v ms j
      have hj (k : ℕ) : chance (fun x => k ≤ pivotWeight v (m::ms) (i,j) x) =
          avg (fun x : Inputs S ms => chance (fun z : S => k ≤ v z+w x)) := by
        change avg (fun z : (Fin m → S) × Inputs S ms => (mark (k≤v (z.1 i)+w z.2):ℚ)) = _
        rw [← avg_equiv (Equiv.prodComm (Inputs S ms) (Fin m → S)),avg_product]
        apply congrArg avg
        funext x
        exact avg_coordinate i (fun z : S => (mark (k≤v z+w x) : ℚ))
      simp only [List.length_cons] at ia ⊢
      rw [hj,exactTail_succ,← ia ha0,hj,← ih j _ ha]
      calc
        _ = avg (fun x : Inputs S ms => u*chance (fun z => a≤v z+w x)+(1-u)*(mark (a+1≤w x) : ℚ)) :=
          congrArg avg (funext (fun x => shifted_law u v T a (w x) ha hv))
        _ = _ := by rw [avg_add,avg_scale,avg_scale]; rfl

#print axioms chance_mass
#print axioms avg_coordinate
#print axioms exactTail_succ
#print axioms pivot_geometric_tail

end Paper7.SmallBall
