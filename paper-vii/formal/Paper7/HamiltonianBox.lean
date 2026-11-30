import Paper7.FullBoxVerifier
import Mathlib.Data.Nat.Size

namespace Paper7.HamiltonianBox

open FullBoxVerifier FiniteThreshold
open scoped BigOperators Classical

variable {E : Type} [Fintype E] [DecidableEq E] {N m B : ℕ}

noncomputable def alphabet (B : ℕ) : Finset ℚ := (Finset.range (2^B)).image Nat.cast

theorem alphabet_card (B : ℕ) : (alphabet B).card=2^B := by
  rw [alphabet,Finset.card_image_of_injective _ (Nat.cast_injective (R:=ℚ)),Finset.card_range]

theorem alphabet_zero (B : ℕ) : (0:ℚ)∈alphabet B := by
  exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (Nat.two_pow_pos B),by simp⟩

omit [Fintype E] [DecidableEq E] in
theorem word_mem (a : Data E B → Bool) (e : E) : (weight a e : ℚ)∈alphabet B := by
  exact Finset.mem_image.mpr ⟨weight a e,Finset.mem_range.mpr (number_lt (fun i => a (e,i))),rfl⟩

omit [DecidableEq E] in
theorem support_cast (a : Data E B → Bool) :
    SoftPolynomial.nonzeroSupport (fun e => (weight a e : ℚ))=
      HamiltonianFamily.selected (support a) := by
  ext e
  simp [SoftPolynomial.nonzeroSupport,HamiltonianFamily.selected,support]

omit [DecidableEq E] in
theorem nonzero_product (a : Data E B → Bool) :
    (∏ e, max 1 (weight a e))=∏ e∈HamiltonianFamily.selected (support a), weight a e := by
  rw [HamiltonianFamily.selected,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro e _
  by_cases h : weight a e=0
  · simp [support,h]
  · simp [support,h,max_eq_right (by omega : 1≤weight a e)]

def evaluate (src : E → Fin N) (out incoming : Fin N → List E) (root : Fin N)
    (a : Data E B → Bool) : ℕ :=
  if (MatchingCircuit.hamiltonian src out incoming root).eval (support a) then
    ∏ e, max 1 (weight a e) else 0

theorem literal_count (src dst : E → Fin N) (out incoming : Fin N → List E)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (root : Fin N) (enum : Fin m ≃ E) (a : Data E B → Bool) :
    Nat.card {y : Input E B ⊕ Fin (FullBoxVerifier.compile enum
        (MatchingCircuit.hamiltonian src out incoming root)).length → Bool //
      DefinitionalCNF.Holds (TruthPartialPins.formula (FullBoxVerifier.compile enum
        (MatchingCircuit.hamiltonian src out incoming root)) a) y}=
      if HamiltonianFamily.selected (support a)∈HamiltonianFamily.family src dst then
        ∏ e∈HamiltonianFamily.selected (support a), weight a e else 0 := by
  rw [FullBoxVerifier.pinned_count,nonzero_product]
  simp only [TruthPins.hamiltonian_accepts src dst out incoming hout hin root]

theorem evaluate_correct (src : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (enum : Fin m ≃ E) (a : Data E B → Bool) :
    Nat.card {y : Input E B ⊕ Fin (FullBoxVerifier.compile enum
        (MatchingCircuit.hamiltonian src out incoming root)).length → Bool //
      DefinitionalCNF.Holds (TruthPartialPins.formula (FullBoxVerifier.compile enum
        (MatchingCircuit.hamiltonian src out incoming root)) a) y}=evaluate src out incoming root a :=
  FullBoxVerifier.pinned_count enum _ a

theorem complete_grid_identity (src dst : E → Fin N) (out incoming : Fin N → List E)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (root : Fin N) (a : Data E B → Bool) (hB : 1≤B) :
    (evaluate src out incoming root a : ℚ)=MvPolynomial.eval (fun e => (weight a e : ℚ))
      (HamiltonianSoft.grid src dst (alphabet B)) := by
  have hcard : 2≤(alphabet B).card := by
    rw [alphabet_card]
    simpa using Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hB
  have hv := (HamiltonianSoft.grid_canonical src dst (alphabet B) (alphabet_zero B) hcard).2.1
    (fun e => (weight a e : ℚ)) (word_mem a)
  rw [hv,support_cast]
  simp only [evaluate,TruthPins.hamiltonian_accepts src dst out incoming hout hin root,nonzero_product]
  split_ifs <;> simp

theorem output_bits (src dst : E → Fin N) (out incoming : Fin N → List E)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (root : Fin N) (a : Data E B → Bool) :
    Nat.size (evaluate src out incoming root a)≤B*N+1 := by
  have hb : evaluate src out incoming root a≤2^(B*N) := by
    unfold evaluate
    split_ifs with h
    · rw [nonzero_product]
      have hs := (TruthPins.hamiltonian_accepts src dst out incoming hout hin root (support a)).mp h
      have hc := HamiltonianFamily.family_card src dst _ hs
      calc
        _≤∏ _e∈HamiltonianFamily.selected (support a), 2^B :=
          Finset.prod_le_prod' (fun e _ => (number_lt (fun i => a (e,i))).le)
        _=2^(B*N) := by rw [Finset.prod_const,hc,pow_mul]
    · exact Nat.zero_le _
  exact (Nat.size_le_size hb).trans_eq Nat.size_pow

theorem full_box_size (G : Fin N → Fin N → Bool) (root : Fin N)
    (enum : Fin m ≃ PermanentEncoding.Edge G) :
    (FullBoxVerifier.compile (B:=B) enum (MatchingCircuit.hamiltonian (PermanentEncoding.src G)
      (GraphEdgeLists.out G) (GraphEdgeLists.incoming G) root)).length≤
        40*(N+1)^3+m*(39*B+16)+2 := by
  rw [FullBoxVerifier.compile_length]
  exact Nat.add_le_add_right (Nat.add_le_add_right (MatchingCircuit.actual_cubic G root) _) _

#print axioms literal_count
#print axioms evaluate_correct
#print axioms complete_grid_identity
#print axioms output_bits
#print axioms full_box_size

end Paper7.HamiltonianBox
