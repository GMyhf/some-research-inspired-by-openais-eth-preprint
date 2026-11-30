import Paper7.NormalBarrierVaryingCuts
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The selected layout may depend on all original bits. Its private
selection region is covered by r_j rectangles. No independence of
the selector, other than the published weights, enters the proof. -/

noncomputable section
namespace Paper7.NormalBarrier.Records
open scoped BigOperators
open DNNF Crossing

variable {V:Type} [Fintype V] [DecidableEq V] {G:Graph V}

def MenuBound (G:Graph V) (ν:(V→Bool)→ℝ) (N:ℕ) (c:ℝ) :=
  ∀{K:Type} [Fintype K] (C:K→Context G) (t:K→ℝ),
    (∀i,Balanced N (C i).side)→(∀i,0≤t i)→
      mass ν (fun z => ∃i,(C i).low (t i) z)≤(∑i,t i)*Real.exp (-c)

theorem support_mono {A:Type*} [Fintype A] (ν:A→ℝ) (hw:∀x,0≤ν x) (P Q:A→Prop)
    (inc:∀x,0<ν x→P x→Q x) : mass ν P≤mass ν Q := by
  apply Finset.sum_le_sum; intro x _
  by_cases pos:0<ν x
  · exact mul_le_mul_of_nonneg_left (ind_mono (inc x pos)) pos.le
  · have zero : ν x=0 := le_antisymm (not_lt.mp pos) (hw x); simp [zero]

theorem Context.low_mono (C:Context G) {s t:ℝ} (st:s≤t) {z:V→Bool} (h:C.low s z) : C.low t z :=
  ⟨h.1,h.2.1.trans st,h.2.2.trans st⟩

variable {J:Type} [Fintype J] (r:J→ℕ) (C:∀j,Fin (r j)→Context G) (select:(V→Bool)→J)
    (T:(V→Bool)→ℝ) (π₀:J→ℝ)

def cost (z:V→Bool) := Real.log (T z)+Real.log (r (select z))-Real.log (π₀ (select z))

theorem code_tail {N:ℕ} {c:ℝ} (ν:(V→Bool)→ℝ) (ν0:∀z,0≤ν z) (law:MenuBound G ν N c)
    (rankPos:∀j,0<r j) (balanced:∀j i,Balanced N (C j i).side)
    (actual:∀z,0<ν z→∃i,(C (select z) i).low (T z) z) (posT:∀z,0<ν z→0<T z)
    (pi0:∀j,0≤π₀ j) (observed:∀z,0<ν z→0<π₀ (select z)) (budgetSum:∑j,π₀ j≤1) (u:ℝ) :
    mass ν (fun z => cost r select T π₀ z≤c-u)≤Real.exp (-u) := by
  let K := (j:J) × Fin (r j)
  let budget (j:J) := Real.exp (c-u)*π₀ j/r j
  have rp (j:J) : 0<(r j:ℝ) := Nat.cast_pos.mpr (rankPos j)
  have bp (j:J) : 0≤budget j := div_nonneg (mul_nonneg (Real.exp_pos _).le (pi0 j)) (rp j).le
  have lp (j:J) (positive:0<π₀ j) : Real.log (budget j)=c-u+Real.log (π₀ j)-Real.log (r j) := by
    dsimp only [budget]
    rw [Real.log_div (ne_of_gt (mul_pos (Real.exp_pos _) positive)) (ne_of_gt (rp j)),
      Real.log_mul (Real.exp_ne_zero _) (ne_of_gt positive),Real.log_exp]
  have sub (z:V→Bool) (hz:0<ν z) (low:cost r select T π₀ z≤c-u) : ∃k:K,(C k.1 k.2).low (budget k.1) z := by
    obtain ⟨i,hi⟩ := actual z hz
    have enough : T z≤budget (select z) := by
      apply (Real.log_le_log_iff (posT z hz) (div_pos (mul_pos (Real.exp_pos _) (observed z hz)) (rp _))).mp
      rw [lp _ (observed z hz)]; dsimp [cost] at low; linarith
    exact ⟨⟨select z,i⟩,(C _ i).low_mono enough hi⟩
  have split : (∑k:K,budget k.1)=Real.exp (c-u)*∑j,π₀ j := by
    rw [Fintype.sum_sigma,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,budget]
    field_simp [ne_of_gt (rp j)]
  have h := (support_mono ν ν0 _ _ sub).trans (law (fun k:K => C k.1 k.2) (fun k => budget k.1)
    (fun k => balanced k.1 k.2) (fun k => bp k.1))
  rw [split,mul_right_comm,←Real.exp_add,show c-u+-c= -u by ring] at h
  exact h.trans ((mul_le_mul_of_nonneg_left budgetSum (Real.exp_pos _).le).trans_eq (mul_one _))

theorem cover_cost {N:ℕ} {c:ℝ} (ν:(V→Bool)→ℝ) (ν0:∀z,0≤ν z) (total:∑z,ν z=1) (law:MenuBound G ν N c)
    (A:J→Context G) (balanced:∀j,Balanced N (A j).side) (t:ℝ) (ht:0≤t)
    (delivered:∀z,0<ν z→∃j,(A j).low t z) :
    Real.exp c≤(Fintype.card J:ℝ)*t := by
  have cover := support_mono ν ν0 (fun _ => True) (fun z => ∃j,(A j).low t z) (fun z hz _ => delivered z hz)
  have cert := cover.trans (law A (fun _ => t) balanced (fun _ => ht))
  simp only [mass,ind_true,mul_one,total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at cert
  rw [Real.exp_neg,←div_eq_mul_inv] at cert
  simpa only [one_mul] using (le_div_iff₀ (Real.exp_pos c)).mp cert

end Paper7.NormalBarrier.Records

#print axioms Paper7.NormalBarrier.Records.code_tail
