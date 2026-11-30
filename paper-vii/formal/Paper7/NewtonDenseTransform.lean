import Paper7.NewtonDenseTriangle
import Mathlib.Algebra.BigOperators.Fin

/-! Applying each materialized difference triangle along a distinct dimension
produces the tensor Newton transform of the supplied table. -/

namespace Paper7.DenseNewton

open scoped BigOperators
open Paper7.FinitePrecision

instance pointFinite : (ns : List ℕ) → Fintype (Point ns)
  | [] => inferInstanceAs (Fintype Unit)
  | n :: ns =>
    letI := pointFinite ns
    inferInstanceAs (Fintype (Fin n × Point ns))

def kernel : (ns : List ℕ) → Point ns → Point ns → ℤ
  | [], _, _ => 1
  | _ :: ns, k, y => differenceWeight k.1 y.1 * kernel ns k.2 y.2

def transform [Sub R] : (ns : List ℕ) → Table R ns → Work (Table R ns)
  | [], a => ⟨a, 0⟩
  | n :: ns, a =>
    let slices := Work.collect (fun i : Fin n => transform ns ((show Vector (Table R ns) n from a)[i]))
    let result := triangle ns n slices.value
    ⟨result.value, slices.operations + result.operations⟩

theorem transform_operations [Sub R] (ns : List ℕ) (a : Table R ns) :
    (transform ns a).operations ≤ ns.prod * ns.sum := by
  induction ns with
  | nil => simp [transform]
  | cons n ns ih =>
    have hc : n.choose 2 ≤ n*n := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    simp only [transform, Work.collect_operations, triangle_operations, List.prod_cons, List.sum_cons]
    calc
      _ ≤ (∑ _i : Fin n, ns.prod * ns.sum) + n*n*ns.prod :=
        Nat.add_le_add (Finset.sum_le_sum (fun i _ => ih _)) (Nat.mul_le_mul_right _ hc)
      _ = _ := by simp; ring

theorem triangle_sum [CommRing R] (ns : List ℕ) (n : ℕ)
    (v : Vector (Table R ns) n) (u : Point ns) (k : Fin n) :
    entry ns (triangle ns n v).value[k] u =
      ∑ i : Fin n, (differenceWeight k i : R) * entry ns v[i] u := by
  let f (i : ℕ) : R := if h : i<n then entry ns v[i] u else 0
  rw [triangle_entry ns n v f u (fun i => by simp [f]) k, fwdDiff_iter_eq_sum_shift]
  have hz (i : ℕ) (h : ¬i<k.val+1) : differenceWeight k i = 0 := by
    have lt : k.val < i := by omega
    simp [differenceWeight, Nat.choose_eq_zero_of_lt lt]
  have he : (∑ j ∈ Finset.range (k.val+1), (differenceWeight k j : R)*f j) =
      ∑ j ∈ Finset.range n, (differenceWeight k j : R)*f j := by
    apply Finset.sum_subset (Finset.range_mono k.isLt)
    intro j _ hj
    simp [hz j (by simpa using hj)]
  calc
    _ = ∑ j ∈ Finset.range (k.val+1), (differenceWeight k j : R)*f j := by
      simp [differenceWeight, zsmul_eq_mul]
    _ = ∑ j ∈ Finset.range n, (differenceWeight k j : R)*f j := he
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      simp [f]

theorem transform_value [CommRing R] (ns : List ℕ) (a : Table R ns) (k : Point ns) :
    entry ns (transform ns a).value k =
      ∑ j : Point ns, (kernel ns k j : R) * entry ns a j := by
  induction ns with
  | nil => cases k; simp [transform, entry, kernel]
  | cons n ns ih =>
    let v : Vector (Table R ns) n := a
    let slices := Work.collect (fun j : Fin n => transform ns v[j])
    change entry ns (triangle ns n slices.value).value[k.1] k.2 =
      ∑ j : Fin n × Point ns, (kernel (n::ns) k j : R) * entry ns v[j.1] j.2
    rw [triangle_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simp only [slices, Work.collect_get, ih, Finset.mul_sum, kernel, Int.cast_mul, mul_assoc]

end Paper7.DenseNewton

#print axioms Paper7.DenseNewton.transform_operations
#print axioms Paper7.DenseNewton.transform_value
