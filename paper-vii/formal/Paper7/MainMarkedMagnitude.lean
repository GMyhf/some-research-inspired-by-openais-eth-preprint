import Paper7.MainMarkedCoordinates
import Mathlib.Data.Nat.Size

/-! Integer marker growth on each original owned block, on any partial group
product, and in a signed or fixed rational linear readout over common
denominators. The bounds use the sum of absolute values of integer numerators. -/
namespace Paper7.MainMarkedMagnitude
open MainMarkedReuse MainGroups
open scoped BigOperators Classical

variable {V F C H : Type} [Fintype V] [DecidableEq V] [Fintype C] [Fintype H]

def mark (M : Finset V) (w : V→Bool→ℤ) (x : V→Bool) := ∏ i∈M,w i (x i)

omit [Fintype V] [DecidableEq V] in
theorem mark_bound (M : Finset V) (w : V→Bool→ℤ) (B : V→ℕ) (x : V→Bool)
    (bounds : ∀ i∈M,∀b,(w i b).natAbs≤2^(B i)) :
    (mark M w x).natAbs≤2^(∑ i∈M,B i) := by
  classical
  have abs_prod (s : Finset V) : (∏ i∈s,w i (x i)).natAbs=∏ i∈s,(w i (x i)).natAbs := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi,Int.natAbs_mul,ih]
  rw [mark,abs_prod,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun i hi => bounds i hi _)

def part (L : Layout V F) (M : Finset V) (groups : Finset (Fin L.ng)) : Finset V :=
  M.filter (fun i => (L.coords.symm i).1∈groups)

omit [Fintype V] [DecidableEq V] in
theorem partial_bound (L : Layout V F) (M : Finset V) (groups : Finset (Fin L.ng))
    (w : V→Bool→ℤ) (B : V→ℕ) (x : V→Bool) (bounds : ∀ i∈M,∀b,(w i b).natAbs≤2^(B i)) :
    (mark (part L M groups) w x).natAbs≤2^(∑i∈M,B i) := by
  have sub : part L M groups⊆M := Finset.filter_subset _ _
  exact (mark_bound _ _ B x (fun i h => bounds i (sub h))).trans
    (Nat.pow_le_pow_right (by decide) (Finset.sum_le_sum_of_subset sub))

omit [Fintype V] in
theorem disjoint_owners (L : Layout V F) (M : Finset V) (s t : Finset (Fin L.ng)) (h : Disjoint s t)
    (w : V→Bool→ℤ) (x : V→Bool) :
    mark (part L M (s∪t)) w x=mark (part L M s) w x*mark (part L M t) w x := by
  have partition : part L M (s∪t)=part L M s∪part L M t := by ext i;simp [part,and_or_left]
  have sep : Disjoint (part L M s) (part L M t) := Finset.disjoint_left.mpr fun _ hi hj =>
    Finset.disjoint_left.mp h (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  rw [mark,mark,mark,partition,Finset.prod_union sep]

def mass (u : C→ℤ) := ∑ j,(u j).natAbs

omit [Fintype H] in
theorem abs_sum (s : Finset H) (f : H→ℤ) : (∑h∈s,f h).natAbs≤∑h∈s,(f h).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)

omit [Fintype H] in
theorem combination (s : Finset H) (u : H→C→ℤ) (m : H→ℤ) (old : H→ℕ) (B : ℕ)
    (cap : ∀h∈s,mass (u h)≤old h) (growth : ∀h∈s,(m h).natAbs≤2^B) :
    mass (fun j => ∑h∈s,m h*u h j)≤2^B*∑h∈s,old h := by
  calc
    _ ≤ ∑ j : C,∑h∈s,(m h*u h j).natAbs := Finset.sum_le_sum (fun j _ => abs_sum s _)
    _ = ∑h∈s,(m h).natAbs*mass (u h) := by
      rw [Finset.sum_comm]
      simp only [mass,Finset.mul_sum,Int.natAbs_mul]
    _ ≤ ∑h∈s,2^B*old h := Finset.sum_le_sum (fun h hh => Nat.mul_le_mul (growth h hh) (cap h hh))
    _ = _ := (Finset.mul_sum ..).symm

omit [Fintype H] in
/-- The supplied Hermite entries have numerators a and common denominator q.
The integer right-hand side is an explicit numerator over exactly q*d. -/
theorem common_form (s : Finset H) (num : H→ℤ) (a : H→ℤ) (d q : ℤ) :
    (∑ h∈s,((a h:ℚ)/(q:ℚ))*((num h:ℚ)/(d:ℚ)))=
      ((∑ h∈s,a h*num h:ℤ):ℚ)/((q*d:ℤ):ℚ) := by
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Fintype H] in
theorem linear_growth (s : Finset H) (u : H→C→ℤ) (a : H→ℤ) (old : H→ℕ) (B : ℕ)
    (cap : ∀h∈s,mass (u h)≤2^B*old h) :
    mass (fun j => ∑h∈s,a h*u h j)≤2^B*(∑h∈s,(a h).natAbs*old h) := by
  calc
    _ ≤ ∑ j : C,∑h∈s,(a h*u h j).natAbs := Finset.sum_le_sum (fun j _ => abs_sum s _)
    _ = ∑h∈s,(a h).natAbs*mass (u h) := by rw [Finset.sum_comm];simp only [mass,Finset.mul_sum,Int.natAbs_mul]
    _ ≤ ∑h∈s,(a h).natAbs*(2^B*old h) := Finset.sum_le_sum (fun h hh => Nat.mul_le_mul_left _ (cap h hh))
    _ = _ := by simp only [Finset.mul_sum];ring_nf

theorem magnitude_bits (z old B : ℕ) (bound : z≤2^B*old) : z.size≤B+old.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact bound.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (Nat.two_pow_pos _))

theorem exact_precision (M : Finset V) (B : V→ℕ) (w : V→Bool→ℕ) (accept : (V→Bool)→Bool)
    (cap : ∀i∈M,∀b,w i b≤2^(B i)) (p : ℕ) (hp : Fintype.card V+∑i∈M,B i<p) :
    let count := ∑x∈Finset.univ.filter (fun x => accept x),∏i∈M,w i (x i)
    count%2^p=count := by
  classical
  apply Nat.mod_eq_of_lt
  calc
    _ ≤ ∑ _x : V→Bool,2^(∑i∈M,B i) := by
      apply (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod' (fun i hi => cap i hi (x i))
    _ = 2^(Fintype.card V+∑i∈M,B i) := by simp [pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) hp

end Paper7.MainMarkedMagnitude
#print axioms Paper7.MainMarkedMagnitude.partial_bound
#print axioms Paper7.MainMarkedMagnitude.linear_growth
#print axioms Paper7.MainMarkedMagnitude.exact_precision
