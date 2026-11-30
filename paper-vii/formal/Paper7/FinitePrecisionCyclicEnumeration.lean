import Paper7.FinitePrecisionCyclicTabulation
import Paper7.LowerNewtonLayout

/-! Instantiate the coordinate-prefix search with the actual cyclic valuation.
Its emitted order is already the triangular interpolation order. -/
namespace Paper7.FinitePrecision.CyclicWork

open LowerNewton.Enumeration
open scoped BigOperators

variable {r : ℕ}

def cap (s : Fin r → ℕ) (p : ℕ) (i : Fin r) := peak (s i) (p-1)
def charge (s : Fin r → ℕ) (p : ℕ) : Charge (cap s p) := fun i x => cyclicLoss (s i) x.val

def traversal (s : Fin r → ℕ) (p : ℕ) := scan r (cap s p) (charge s p) p

theorem within_degree (s : Fin r → ℕ) (p : ℕ) (i : Fin r) : cap s p i≤maxCyclicDegree s p := by
  rw [cap,peak_decompose,maxCyclicDegree]
  exact Nat.add_le_add (Finset.single_le_sum (f:=fun j => 2^(s j+1)-1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    (Nat.mul_le_mul_left _ (Finset.le_sup (f:=fun j => 2^s j) (Finset.mem_univ i)))

theorem traversal_cost (s : Fin r → ℕ) {p : ℕ} (hp : 0<p) :
    (traversal s p).steps ≤ (r+1)*(maxCyclicDegree s p+3)*(traversal s p).rows.length :=
  scan_cost r (cap s p) (charge s p) (by intro i; simp [charge,cyclicLoss]) _ (within_degree _ _) _ hp

theorem traversal_member (s : Fin r → ℕ) (p : ℕ) (x : ClosedBox (cap s p)) :
    x∈(traversal s p).rows ↔ jointCyclicOrder s (fun i => (x i).val)<p :=
  admitted _ _ _ _ _

theorem traversal_order (s : Fin r → ℕ) (p : ℕ) : (traversal s p).rows.Pairwise Earlier :=
  ordered .. 

def indices (s : Fin r → ℕ) (p : ℕ) : Fin (traversal s p).rows.length ≃ support s p :=
  (equivalence _ (traversal_order s p)).trans
    ⟨fun x => ⟨x.val,(traversal_member _ _ _).mp x.property⟩,
     fun x => ⟨x.val,(traversal_member _ _ _).mpr x.property⟩,
     fun _ => rfl,fun _ => rfl⟩

theorem actual_index (s : Fin r → ℕ) (p : ℕ) (j : Fin (traversal s p).rows.length) :
    (indices s p j).val=(traversal s p).rows[j] := rfl

theorem correct_order (s : Fin r → ℕ) (p : ℕ) : LowerNewton.Ordered (nodeVector (indices s p)) := by
  intro i j h
  by_contra! bad
  have later := (List.pairwise_iff_getElem.mp (traversal_order s p)) j.val i.val j.isLt i.isLt bad
  apply later
  intro t
  have comp := h t
  change ((nodeVector (indices s p))[i] t).val≤((nodeVector (indices s p))[j] t).val at comp
  simpa only [nodeVector,Fin.getElem_fin,Vector.getElem_ofFn,position,actual_index] using comp

def prepare (s : Fin r → ℕ) {p : ℕ}
    (program : CyclicInputs s→TreeDescent.Elimination.Computation (Word p)) :=
  let original := acquire s program
  LowerNewton.run (nodeVector (indices s p)) (samples s original.value)

theorem prepared {p : ℕ} (s : Fin r → ℕ) (hp : 0<p)
    (program : CyclicInputs s→TreeDescent.Elimination.Computation (Word p))
    (j : Fin (traversal s p).rows.length) :
    (prepare s program).output[j][0] = coefficient (fun x => (program x).value) (indices s p j) :=
  computed_coefficients s hp _ _ (correct_order _ _) j

theorem preparation_cost {p T : ℕ} (s : Fin r → ℕ) (hp : 0<p)
    (program : CyclicInputs s→TreeDescent.Elimination.Computation (Word p)) (clock : ∀ g, (program g).steps≤T) :
    let K := (traversal s p).rows.length
    let D := maxCyclicDegree s p
    (acquire s program).steps ≤ (∏ i, 2^(s i+1))*T ∧
    (traversal s p).steps ≤ (r+1)*(D+3)*K ∧
    (prepare s program).acquisitions=K ∧
    (prepare s program).pascalAdditions+(prepare s program).substitutionOps ≤ 3*(r+1)*(K+D+1)^2 :=
  ⟨full_table_bits s program clock,traversal_cost _ hp,preprocessing_words s _ _⟩

end Paper7.FinitePrecision.CyclicWork

#print axioms Paper7.FinitePrecision.CyclicWork.prepared
#print axioms Paper7.FinitePrecision.CyclicWork.preparation_cost
