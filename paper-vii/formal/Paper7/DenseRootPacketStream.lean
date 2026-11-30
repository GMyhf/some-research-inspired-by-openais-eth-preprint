import Paper7.FinitePrecisionRootProbes
import Paper7.FinitePrecisionPacketCircuit
import Paper7.CircuitBlocksLocalVerdict

/-! A tail-recursive streaming evaluation of the packet formula E4.1.
The only binary mask enumerated is the current packet's real columns.
The same evaluator supplies the individual samples for interpolation. -/
namespace Paper7.DenseRootPacketStream
open NativePackets CircuitBlocks.Boundary.BlockEntry
open scoped BigOperators

def loop (step : ℕ → S → S) : ℕ → ℕ → S → S
  | 0, _, value => value
  | remaining + 1, j, value => loop step remaining (j + 1) (step j value)

private theorem loop_range (step : ℕ → S → S) (n j : ℕ) (value : S) :
    loop step n j value = (List.range' j n).foldl (fun z k => step k z) value := by
  induction n generalizing j value with
  | zero => rfl
  | succ n ih => rw [loop, List.range'_succ, List.foldl_cons, ih]

def accum {R : Type} [CommRing R] (product : Bool) (n : ℕ) (f : ℕ → R) :=
  if product then loop (fun j z => z * f j) n 0 1 else loop (fun j z => z + f j) n 0 0

theorem accum_sum {R : Type} [CommRing R] (n : ℕ) (f : ℕ → R) :
    accum false n f = ∑ i ∈ Finset.range n, f i := by
  simp only [accum, Bool.false_eq_true, if_false, loop_range, ← List.range_eq_range']
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ih]; rfl

theorem accum_prod {R : Type} [CommRing R] (n : ℕ) (f : ℕ → R) :
    accum true n f = ∏ i ∈ Finset.range n, f i := by
  simp only [accum, if_true, loop_range, ← List.range_eq_range']
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, Finset.prod_range_succ, ih]; rfl

def indexed {R : Type} [CommRing R] (product : Bool) {n : ℕ} (f : Fin n → R) : R :=
  accum product n (fun j => if h : j < n then f ⟨j,h⟩ else 0)

theorem indexed_sum {R : Type} [CommRing R] {n : ℕ} (f : Fin n → R) :
    indexed false f = ∑ i, f i := by
  rw [indexed, accum_sum, ← Fin.sum_univ_eq_sum_range]
  simp only [dif_pos (Fin.isLt _)]

theorem indexed_prod {R : Type} [CommRing R] {n : ℕ} (f : Fin n → R) :
    indexed true f = ∏ i, f i := by
  rw [indexed, accum_prod, ← Fin.prod_univ_eq_prod_range]
  simp only [dif_pos (Fin.isLt _)]

variable {a B : ℕ} (G : Layout a B) {R : Type} [CommRing R]

def packet (r : RowUnary G R) (c : ColUnary G R) (K : MatrixEntry G R) (k : Fin B) : R :=
  accum false (2 ^ G.cols k) fun mask =>
    let bit := digits (G.cols k) mask
    let column := indexed true (fun j => c k j (bit j))
    let row := indexed true fun i =>
      let z := indexed false (fun j => if bit j then K k i j else 0)
      r k i false + (r k i true - r k i false) * z
    column * row

def run (r : RowUnary G R) (c : ColUnary G R) (K : MatrixEntry G R) : R :=
  indexed true (packet G r c K)

theorem correct (r : RowUnary G R) (c : ColUnary G R) (K : MatrixEntry G R) :
    run G r c K = small G r c K := by
  rw [run, indexed_prod, small]
  apply Finset.prod_congr rfl
  intro k _
  rw [packet, accum_sum, ← Fin.sum_univ_eq_sum_range]
  simp only [indexed_prod, indexed_sum, form]
  let weight := fun x : Fin (G.cols k) → Bool => (∏ j, c k j (x j)) *
    ∏ i, (r k i false + (r k i true - r k i false) * ∑ j, if x j then K k i j else 0)
  exact (digitOrder (G.cols k)).sum_comp weight

theorem visits : (∑ k, 2 ^ G.cols k) ≤ B * 2 ^ (2 ^ a) := by
  calc (∑ k, 2 ^ G.cols k) ≤ ∑ _k : Fin B, 2 ^ (2 ^ a) := by
         apply Finset.sum_le_sum
         intro k _
         apply Nat.pow_le_pow_right (by decide)
         simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (G.col_inj k)
       _ = _ := by simp

end Paper7.DenseRootPacketStream
#print axioms Paper7.DenseRootPacketStream.correct
#print axioms Paper7.DenseRootPacketStream.visits
