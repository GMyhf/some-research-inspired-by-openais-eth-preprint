import Paper7.FinitePrecisionRadixPolynomial

/-! A primitive polynomial of reduced degree at most d has a genuinely
nonzero value at factorial precision on the unscaled digit simplex. The
original polynomial can have unbounded degree. -/

namespace Paper7.RadixGrid

open scoped BigOperators
open ScaledGridTransfer

variable {I R : Type*} [Fintype I] [CommRing R] [IsDomain R] [IsLocalRing R]

def order (α : I →₀ ℕ) : ℕ := ∑ i, α i

theorem order_sum (α : I →₀ ℕ) : α.sum (fun _ j => j) = order α :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

omit [IsDomain R] [IsLocalRing R] in
theorem order_le_degree {F : MvPolynomial I R} {α : I→₀ℕ} (h : α ∈ F.support) :
    order α ≤ F.totalDegree := (order_sum α) ▸ MvPolynomial.le_totalDegree h

omit [IsDomain R] [IsLocalRing R] in
private theorem box_finite_sum {J : Type*} (α : I→₀ℕ) (x wt : (i : I) → Fin (α i+1)→R)
    (S : Finset J) (f : J→MvPolynomial I R) :
    boxSum α x wt 1 (∑ j ∈ S,f j) = ∑ j ∈ S,boxSum α x wt 1 (f j) := by
  simp only [boxSum,map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- No normalization or nonvanishing sample is an input. The nonzero residue
polynomial is given and its highest actual monomial forces a surviving value. -/
theorem primitive_sample (q : ℕ) (hq : 1<q) (π : R) (hπ0 : π≠0)
    (hπ : IsLocalRing.residue R π=0) (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun d => IsLocalRing.residue R (digit d))) (F : MvPolynomial I R)
    (hprim : MvPolynomial.map (IsLocalRing.residue R) F ≠ 0) (d : ℕ)
    (hdeg : (MvPolynomial.map (IsLocalRing.residue R) F).totalDegree ≤ d) :
    ∃ u : I→ℕ, (∑ i,u i) ≤ d ∧ ¬π^(factorialLoss q d+1) ∣
      MvPolynomial.eval (fun i => node q hq π digit (u i)) F := by
  classical
  let res := IsLocalRing.residue R
  let red := MvPolynomial.map res F
  have hs : red.support.Nonempty := by
    by_contra! h
    exact hprim (MvPolynomial.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h))
  obtain ⟨α,hα,hmax⟩ := Finset.exists_max_image red.support order hs
  have had : order α ≤ d := (order_le_degree hα).trans hdeg
  have hcoef : res (F.coeff α) ≠ 0 := by
    simpa only [red,MvPolynomial.coeff_map] using MvPolynomial.mem_support_iff.mp hα
  have hraw : α ∈ F.support := MvPolynomial.mem_support_iff.mpr (fun hz => hcoef (by rw [hz,map_zero]))
  let x (i : I) (j : Fin (α i+1)) := node q hq π digit j
  let loss (i : I) := factorialLoss q (α i)
  choose w hw using (fun (i : I) (j : Fin (α i+1)) => denominator_dvd q (α i) hq π hπ digit h0 hsep j)
  have hw' (i : I) (j : Fin (α i+1)) : w i j * denominator (x i) j = π^(loss i) := by
    rw [mul_comm]; exact (hw i j).symm
  let m (β : I→₀ℕ) := ∏ i, moment (x i) (β i)
  let A := ∑ β ∈ F.support, F.coeff β * m β
  have hA : res A = res (F.coeff α) := by
    dsimp only [A]
    rw [map_sum,Finset.sum_eq_single α]
    · simp [m,moment_small]
    · intro β _ hne
      by_cases hl : ∀ i, α i≤β i
      · have hstrict : ∃ i, α i<β i := by
          by_contra! hn
          exact hne (Finsupp.ext (fun i => le_antisymm (hn i) (hl i)))
        have hb : order α < order β := Finset.sum_lt_sum (fun i _ => hl i)
          (by obtain ⟨i,hi⟩ := hstrict; exact ⟨i,Finset.mem_univ i,hi⟩)
        have hred : β ∉ red.support := fun hm => hb.not_ge (hmax β hm)
        have hz : res (F.coeff β)=0 := by
          simpa only [red,MvPolynomial.coeff_map] using MvPolynomial.notMem_support_iff.mp hred
        rw [map_mul,hz,zero_mul]
      · obtain ⟨i,hi⟩ : ∃ i, β i<α i := by simpa only [not_forall,not_le] using hl
        have hz : m β=0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [moment_small _ hi.le,hi.ne'])
        rw [hz,mul_zero,map_zero]
    · exact fun hn => False.elim (hn hraw)
  have hbox : boxSum α x w 1 F = π^(∑ i,loss i)*A := by
    calc
      _ = ∑ β ∈ F.support, boxSum α x w 1 (MvPolynomial.monomial β (F.coeff β)) := by
        rw [← box_finite_sum,← MvPolynomial.as_sum]
      _ = _ := by
        rw [show (π^(∑ i,loss i))*A = ∑ β ∈ F.support, π^(∑ i,loss i)*(F.coeff β*m β) by
          simp only [A,Finset.mul_sum]]
        apply Finset.sum_congr rfl
        intro β _
        have he := box_monomial α β x w (fun i => (node_injective q hq π hπ0 hπ digit h0 hsep).comp
          Fin.val_injective) π 0 loss hw' (F.coeff β)
        simpa only [pow_zero,zero_mul,add_zero,m,mul_left_comm] using he
  by_contra! hz
  have hv : π^((∑ i,loss i)+1) ∣ boxSum α x w 1 F := by
    apply Finset.dvd_sum
    intro t _
    apply dvd_mul_of_dvd_right
    have ht : (∑ i,(t i).val) ≤ d := (Finset.sum_le_sum
      (fun i _ => Nat.le_of_lt_succ (t i).isLt)).trans had
    have hL : (∑ i,loss i) ≤ factorialLoss q d :=
      (sum_factorialLoss q hq α).trans (factorialLoss_mono q hq had)
    simpa only [one_mul,x] using (pow_dvd_pow π (Nat.succ_le_succ hL)).trans (hz _ ht)
  rw [hbox,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ hπ0)] at hv
  obtain ⟨v,hv⟩ := hv
  exact hcoef (by rw [← hA,hv,map_mul,hπ,zero_mul])

#print axioms primitive_sample

end Paper7.RadixGrid
