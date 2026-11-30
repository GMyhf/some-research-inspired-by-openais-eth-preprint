import Paper7.NormalBarrierRecordTensor
import Paper7.NormalBarrierPhysical

/-! In a true natural-number contraction with a zero/one answer any
jointly useful boundary value is one. The healthy unilateral lists
are a subset of the actual nonzero lists after every ring readout
whose reduction recovers the low bit. -/

noncomputable section
namespace Paper7.NormalBarrier.Records
open scoped BigOperators
attribute [local instance] Classical.propDecidable
open DNNF Crossing
variable {X Y J:Type} [Fintype J]

def useful (l:J→X→ℕ) (r:J→Y→ℕ) (j:J) := (∃x,0<l j x)∧∃y,0<r j y
def leftUse (l:J→X→ℕ) (r:J→Y→ℕ) (j:J) (x:X) := useful l r j∧0<l j x
def rightUse (l:J→X→ℕ) (r:J→Y→ℕ) (j:J) (y:Y) := useful l r j∧0<r j y

theorem pair_is_one (l:J→X→ℕ) (r:J→Y→ℕ) (small:∀x y,∑j,l j x*r j y≤1)
    (j:J) (x:X) (y:Y) (a:0<l j x) (b:0<r j y) : l j x=1 ∧ r j y=1 := by
  have prod := (Finset.single_le_sum (f := fun i => l i x*r i y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (small x y)
  have left := Nat.mul_le_mul_left (l j x) (show 1≤r j y from b)
  have right := Nat.mul_le_mul_right (r j y) (show 1≤l j x from a)
  simp only [mul_one,one_mul] at left right
  omega

theorem useful_one (l:J→X→ℕ) (r:J→Y→ℕ) (small:∀x y,∑j,l j x*r j y≤1) (j:J) :
    (∀x,leftUse l r j x→l j x=1) ∧ (∀y,rightUse l r j y→ r j y=1) := by
  constructor
  · rintro x ⟨⟨_,y,b⟩,a⟩; exact (pair_is_one l r small j _ _ a b).1
  · rintro y ⟨⟨⟨x,a⟩,_⟩,b⟩; exact (pair_is_one l r small j _ _ a b).2

theorem useful_product (l:J→X→ℕ) (r:J→Y→ℕ) (small:∀x y,∑j,l j x*r j y≤1) (j:J) (x:X) (y:Y) :
    ind (leftUse l r j x)*ind (rightUse l r j y)=(l j x*r j y:ℕ) := by
  by_cases a:0<l j x <;> by_cases b:0<r j y
  · obtain ⟨e,k⟩ := pair_is_one l r small j x y a b
    have use : useful l r j := ⟨⟨x,a⟩,y,b⟩
    simp [leftUse,rightUse,ind,use,e,k]
  · have eq : r j y=0 := by omega
    simp [leftUse,rightUse,ind,eq]
  · have eq : l j x=0 := by omega
    simp [leftUse,rightUse,ind,eq]
  · have eq : l j x=0 := by omega
    simp [leftUse,rightUse,ind,eq]

theorem persistent {R:Type*} [CommRing R] (φ:R→+*ZMod 2) (a:R) (n:ℕ)
    (same:φ a=(n:ZMod 2)) (one:n=1) : a≠0 := by
  rintro rfl; simp [one] at same

variable {I:Type} [Fintype I] [DecidableEq I]

theorem moment_support (P:(I→Bool)→Prop) : moment (fun x => ind (P x))=mass (mu (1/3)) P := by
  unfold moment mass
  apply Finset.sum_congr rfl; intro x _; by_cases h:P x <;> simp [ind,h]

theorem unique_lists (l r:J→(I→Bool)→ℕ)
    (eq:∀x y,(∑j,l j x*r j y)=if good x y then 1 else 0) :
    (4/3:ℝ)^Fintype.card I ≤
      (∑x,mu (1/3) x*(active (leftUse l r) x:ℝ))*(∑y,mu (1/3) y*(active (rightUse l r) y:ℝ)) := by
  classical
  have small (x y:I→Bool) : ∑j,l j x*r j y≤1 := by rw [eq]; split <;> decide
  have sums (x y:I→Bool) : ∑j,ind (leftUse l r j x)*ind (rightUse l r j y)=ind (good x y) := by
    simp_rw [useful_product l r small]
    rw [←Nat.cast_sum,eq]
    by_cases h:good x y <;> simp [ind,h]
  have main := signed_unique (fun j x => ind (leftUse l r j x)) (fun j y => ind (rightUse l r j y)) sums
  simpa only [moment_support,marginal] using main

end Paper7.NormalBarrier.Records

#print axioms Paper7.NormalBarrier.Records.unique_lists
