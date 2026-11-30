import Paper7.ColorCNF
import Paper7.ColorFactorDegree

namespace Paper7.ColorCNF

open ColorFlags ColorPrefix CNFCloning
open scoped BigOperators Classical

variable {E V : Type} [Fintype E] [Fintype V]

def entries (d : V → ℕ) (q : ℕ) : ℕ := ∑ v, q^(d v)

theorem ports_price (d : V → ℕ) (q Δ : ℕ) (hq : 0<q) (hd : ∀ v, d v≤Δ)
    (hends : ∑ v, d v=2*Fintype.card E) : q*Fintype.card E≤Δ*entries d q := by
  have hl (v : V) : q*d v≤d v*q^(d v) := by
    by_cases h : d v=0
    · simp [h]
    · have hh : q≤q^(d v) := by
        have hp := Nat.pow_le_pow_right hq (by omega : 1≤d v)
        simpa using hp
      nlinarith
  calc
    _≤q*(∑ v,d v) := by rw [hends]; nlinarith
    _=∑ v, q*d v := Finset.mul_sum ..
    _≤∑ v, d v*q^(d v) := Finset.sum_le_sum (fun v _ => hl v)
    _≤∑ v, Δ*q^(d v) := Finset.sum_le_sum (fun v _ => Nat.mul_le_mul_right _ (hd v))
    _=Δ*entries d q := (Finset.mul_sum ..).symm

theorem native_size (d : V → ℕ) (port : ∀ v, Fin (d v) → E) (q Δ : ℕ)
    (hq : 0<q) (hd : ∀ v, d v≤Δ) (hends : ∑ v, d v=2*Fintype.card E) :
    let code := colorCode q
    (compile d port code).length≤(10*Δ+2)*entries d q ∧
    Fintype.card (Vars d port code)≤(12*Δ+2)*entries d q ∧
    (formula d port code).length≤(42*Δ+8)*entries d q := by
  let b := Nat.clog 2 q
  let code := colorCode q
  have hq' := dyadic_alphabet q hq
  have hb : b≤2^b := Nat.le_of_lt Nat.lt_two_pow_self
  have he := ports_price (E:=E) d q Δ hq hd hends
  have hpre : (prefixes E b).length≤8*Δ*entries d q := by
    have hp := prefixes_cost (E:=E) b
    have hpow : 2^(b+1)+2*b≤8*q := by rw [pow_succ]; change 2^b≤2*q at hq'; omega
    have hm := Nat.mul_le_mul_left (Fintype.card E) hpow
    nlinarith
  have ht : (∑ v, q^(d v)*(2*d v+2))≤(2*Δ+2)*entries d q := by
    rw [entries,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    have hv := hd v
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (q^(d v))
      (show 2*d v+2≤2*Δ+2 by omega)
  have hg : (compile d port code).length≤(10*Δ+2)*entries d q := by
    rw [compile_cost]
    nlinarith
  have hv : Fintype.card (Vars d port code)≤(12*Δ+2)*entries d q := by
    simp only [Vars,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    change Fintype.card E*b+(compile d port code).length≤_
    change 2^b≤2*q at hq'
    have hh : b*Fintype.card E≤2*Δ*entries d q := by nlinarith
    nlinarith
  refine ⟨hg,hv,?_⟩
  have hc := (formula_size d port code).1
  change (formula d port code).length≤4*(compile d port code).length+Fintype.card E*2^b at hc
  change 2^b≤2*q at hq'
  nlinarith

theorem cloned_size (d : V → ℕ) (port : ∀ v, Fin (d v) → E) (q Δ : ℕ)
    (hq : 0<q) (hd : ∀ v, d v≤Δ) (hends : ∑ v, d v=2*Fintype.card E) :
    let F := formula d port (colorCode q)
    Fintype.card (Clone F)≤(138*Δ+26)*entries d q ∧
    (encode F).length≤(180*Δ+34)*entries d q ∧
    (∀ c∈encode F,c.length≤3) ∧ (∀ v,occurrences (encode F) v≤3) := by
  let F := formula d port (colorCode q)
  obtain ⟨_,hv,hc⟩ := native_size d port q Δ hq hd hends
  have hw := (formula_size d port (colorCode q)).2
  have hl : (F.map List.length).sum≤3*F.length := by
    have hs (L : List (List (Vars d port (colorCode q) × Bool)))
        (hh : ∀ c∈L, c.length≤3) : (L.map List.length).sum≤3*L.length := by
      induction L with
      | nil => simp
      | cons a L ih =>
        have ha := hh a (by simp)
        have hi := ih (fun c hc => hh c (by simp [hc]))
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        omega
    exact hs F hw
  have hV := clone_card F
  have hC := encode_size F
  refine ⟨?_,?_,encode_width F hw,occurrence_three F⟩ <;> nlinarith

#print axioms ports_price
#print axioms native_size
#print axioms cloned_size

end Paper7.ColorCNF
