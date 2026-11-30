import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A zero-mean vector whose sums on all r-subsets are bounded above
has bounded coordinates when 0<r<N. Averaging over all permutations
gives a uniform lower bound on each subset sum. -/

noncomputable section
namespace Paper7.ReadoutForster
open scoped BigOperators
variable {I:Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem perm_total (t:I→ℝ) (zero:∑j,t j=0) (i:I) : (∑p:Equiv.Perm I,t (p i))=0 := by
  classical
  have same (j:I) : (∑p:Equiv.Perm I,t (p j))=∑p:Equiv.Perm I,t (p i) := by
    simpa [Equiv.Perm.mul_apply] using
      Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun p:Equiv.Perm I => t (p i))
  have all : (∑j:I,∑p:Equiv.Perm I,t (p j))=0 := by
    rw [Finset.sum_comm]
    simp [fun p:Equiv.Perm I => (Equiv.sum_comp p t).trans zero]
  simp_rw [same] at all
  simpa [Fintype.card_pos.ne',nsmul_eq_mul] using all

def SubsetBound (t:I→ℝ) (r:ℕ) (L:ℝ) := ∀s:Finset I,s.card=r→∑i∈s,t i≤L

theorem lower_subset (t:I→ℝ) (zero:∑j,t j=0) {r:ℕ} {L:ℝ} (upper:SubsetBound t r L)
    (s:Finset I) (hs:s.card=r) : L-(Fintype.card (Equiv.Perm I):ℝ)*L≤∑i∈s,t i := by
  let a (p:Equiv.Perm I) := ∑i∈s,t (p i)
  have sum : ∑p,a p=0 := by
    dsimp [a]; rw [Finset.sum_comm]; simp [perm_total t zero]
  have nonneg (p:Equiv.Perm I) : 0≤L-a p := by
    have h := upper (s.map p.toEmbedding) (by simpa using hs)
    simpa [a,Finset.sum_map,sub_nonneg] using h
  have pick := Finset.single_le_sum (s := (Finset.univ:Finset (Equiv.Perm I))) (f := fun p => L-a p)
    (fun p _ => nonneg p) (Finset.mem_univ (1:Equiv.Perm I))
  rw [Finset.sum_sub_distrib,sum,sub_zero] at pick
  simp [a,nsmul_eq_mul] at pick
  linarith

theorem subset_diameter (t:I→ℝ) (zero:∑j,t j=0) {r:ℕ} (hr:0<r) (rn:r<Fintype.card I)
    {L:ℝ} (hL:0≤L) (upper:SubsetBound t r L) (i j:I) : t i-t j≤(Fintype.card (Equiv.Perm I):ℝ)*L := by
  classical
  by_cases same:i=j
  · subst j; rw [sub_self]; positivity
  let pool := (Finset.univ.erase i).erase j
  have hpool : r-1≤pool.card := by
    simp only [pool,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm same,Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]; omega
  obtain ⟨T,inpool,ct⟩ := Finset.exists_subset_card_eq hpool
  have hi : i∉T := by intro hit; have h := inpool hit; simp [pool] at h
  have hj : j∉T := by intro hit; have h := inpool hit; simp [pool] at h
  have a := upper (insert i T) (by rw [Finset.card_insert_of_notMem hi,ct]; omega)
  have b := lower_subset t zero upper (insert j T) (by rw [Finset.card_insert_of_notMem hj,ct]; omega)
  rw [Finset.sum_insert hi] at a
  rw [Finset.sum_insert hj] at b
  linarith

theorem bounded_coordinates (t:I→ℝ) (zero:∑j,t j=0) {r:ℕ} (hr:0<r) (rn:r<Fintype.card I)
    {L:ℝ} (hL:0≤L) (upper:SubsetBound t r L) (i:I) : |t i|≤(Fintype.card (Equiv.Perm I):ℝ)*L := by
  let B := (Fintype.card (Equiv.Perm I):ℝ)*L
  have pos : 0<(Fintype.card I:ℝ) := by positivity
  have a := Finset.sum_le_sum (s := (Finset.univ:Finset I)) (fun j _ => subset_diameter t zero hr rn hL upper i j)
  have b := Finset.sum_le_sum (s := (Finset.univ:Finset I)) (fun j _ => subset_diameter t zero hr rn hL upper j i)
  simp only [Finset.sum_sub_distrib,zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,zero_sub,sub_zero] at a b
  apply abs_le.mpr
  constructor
  · have h : (Fintype.card I:ℝ)*(-t i)≤(Fintype.card I:ℝ)*B := by simpa [B] using b
    have n : -t i≤B := le_of_mul_le_mul_left h pos
    dsimp [B] at n; linarith
  · exact le_of_mul_le_mul_left a pos

end Paper7.ReadoutForster

#print axioms Paper7.ReadoutForster.bounded_coordinates
