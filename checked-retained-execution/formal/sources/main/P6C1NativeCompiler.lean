import P6C1PhysicalSource
import P6C1LinearBounds

/-! Paper 6, Proposition C1: the exhaustive local input reads and the
cached arithmetic DAG in a single program.  The same program works for
every assignment to the fixed producer topology, over Nat or mod 2^p.
There are no subtraction, test, contraction or answer-oracle gates. -/
namespace Paper6.C1

set_option autoImplicit false
set_option warningAsError true
set_option Elab.async false

universe u a r
variable {J : Type u} {A : Type a} {R : Type r} {n : ℕ}

noncomputable def fixedReadOrder (J : Type u) [Fintype J] :
    J × Bool ≃ Fin (Fintype.card (J × Bool)) :=
  Fintype.equivFin (J × Bool)

noncomputable def tableRun [Fintype J] [Semiring R] (table : FixedRawTable J A)
    (C : BoolCircuit J n) (s : J → Bool) (i : Fin n) : R × R :=
  runPreloaded C (fixedReadOrder J) (fun key => table.rail s key.1 key.2) i

noncomputable def tableWork [Fintype J] (C : BoolCircuit J n) : ℕ :=
  (rawKeyStream (fixedReadOrder J)).toArray.size + (compile C).slots

theorem table_work_exact [Fintype J] (C : BoolCircuit J n) :
    tableWork C = 2 * Fintype.card J + 3 * andCount C := by
  rw [tableWork, compile_work_with_preload, compile_work_exact]

theorem table_run_correct [Fintype J] [Semiring R] (table : FixedRawTable J A)
    (C : BoolCircuit J n) (s : J → Bool) (i : Fin n) :
    tableRun (R:=R) table C s i = bitPair (C.eval s i) := by
  exact (run_preloaded_correct_and_cost C (fixedReadOrder J)
    (fun key => table.rail (R:=R) s key.1 key.2) s (table.two_rails s) i).1

/-- C1 at every retained gate, and hence at a designated final output.
The charge counts source evaluations and binary scalar gates; it does
not charge free wiring as extra work or claim a bit-machine clock. -/
structure LocalTableGuarantee [Fintype J] (table : FixedRawTable J A)
    (C : BoolCircuit J n) : Prop where
  legalInputs : ∀ j rail, table.legal (table.address j rail)
  workEq : tableWork C = 2 * Fintype.card J + 3 * andCount C
  workLe : tableWork C ≤ 2 * Fintype.card J + 3 * logicCount C
  mulEq : mulCount (compile C).code = 2 * andCount C
  addEq : addCount (compile C).code = andCount C
  natural : ∀ s i, tableRun (R:=ℕ) table C s i = bitPair (C.eval s i)
  modulo : ∀ p : ℕ, 0 < p → ∀ s i,
    tableRun (R:=ZMod (2^p)) table C s i = bitPair (C.eval s i)
  distinct : ∀ p : ℕ, 0 < p →
    bitValue (R:=ZMod (2^p)) false ≠ bitValue (R:=ZMod (2^p)) true

theorem local_table_universality [Fintype J] (table : FixedRawTable J A)
    (C : BoolCircuit J n) : LocalTableGuarantee table C := by
  refine ⟨table.admitted, table_work_exact C, ?_, compile_mul_count C, compile_add_count C,
    table_run_correct table C, fun p _ => table_run_correct (R:=ZMod (2^p)) table C,
    precision_distinguishes⟩
  rw [tableWork, compile_work_with_preload]
  exact compile_work_bound C

section F1

open F5R60 F5R61 F5R62.PhysicalEmit NativeRails

variable {V E T : Type} [Fintype V] [DecidableEq V] [DecidableEq T]

/-- For every switch word the compiler looks up the same original clause
row indices on the same ordered F1 port topology. These are real local
table entries, although the negative-rail tuple cannot be a globally
copy-consistent pair of bits. -/
theorem original_f1_uncontracted_c1 (G : RequestGraph V E T)
    (vs : Listing V) (es : Listing E) (ts : Listing T)
    (C : BoolCircuit V n) :
    (∀ s : V → Bool,
      clausePorts (f1ActualCNF (withSwitchBits G s) vs es ts) =
        clausePorts (f1ActualCNF G vs es ts)) ∧
    (∀ a : V, switchAddress true 0 = true ∧ switchAddress true 1 = true ∧
      switchAddress false 0 = true ∧ switchAddress false 1 = false ∧
      (∀ (s : V → Bool) (b : PrivatePos V E T → Bool) (d : Bool × Bool),
        b (.sw a 0) = true → b (.sw a 1) = false →
        ¬ PhysicalPrinted (withSwitchBits G s)
          (generatedPrintedCycles (withSwitchBits G s) vs es ts) b d)) ∧
    LocalTableGuarantee (originalF1Table G vs es ts) C := by
  refine ⟨fun s => f1_emitted_port_topology_fixed G s vs es ts, ?_,
    local_table_universality (originalF1Table G vs es ts) C⟩
  intro a
  exact ⟨(switch_address_ports true).1, (switch_address_ports true).2,
    (switch_address_ports false).1, (switch_address_ports false).2,
    fun s b d => off_diagonal_cannot_satisfy_copy_cycles (withSwitchBits G s) _ a b d⟩

end F1

section UncontractedPin

open scoped Polynomial
open Polynomial J6R10Repack J6R14SpecializedBox J8Physical NativeRails

variable {Packet U S V G : Type} {P : V → Type} {L : ℕ} [Fintype S]

/-- Read the actual pin-column input word in the original oriented entry
file, at the precision tagged at creation. -/
noncomputable def pinQuery (d : Layout Packet U S V G P L)
    (f : ℤ[X]) (ell p : ℕ) (F : OldTables d) (hf : f.Monic) (s : S → Bool)
    (key : S × Bool) : Residue f ell p :=
  (orientedEntryFile d f ell p F s (.inr (.inl key.1))).read hf p
    (nativePinAddress d key.1 key.2)

theorem original_oriented_pin_c1 (d : Layout Packet U S V G P L)
    (f : ℤ[X]) (ell p : ℕ) (F : OldTables d) (hf : f.Monic)
    (C : BoolCircuit S n) :
    (∀ a, nativePinAddress d a true ≠ nativePinAddress d a false) ∧
    (∀ s i, runPreloaded C (fixedReadOrder S) (pinQuery d f ell p F hf s) i =
      bitPair (R:=Residue f ell p) (C.eval s i)) ∧
    tableWork C ≤ 2 * Fintype.card S + 3 * logicCount C := by
  refine ⟨native_pin_address_distinct d, ?_, ?_⟩
  · intro s i
    refine (run_preloaded_correct_and_cost C (fixedReadOrder S)
      (pinQuery d f ell p F hf s) s ?_ i).1
    intro a
    simp only [pinQuery, actual_native_pin_read, if_true, Bool.false_eq_true, if_false, bitPair, bitValue]
  · rw [tableWork, compile_work_with_preload]
    exact compile_work_bound C

end UncontractedPin

#print axioms tableRun
#print axioms table_work_exact
#print axioms table_run_correct
#print axioms local_table_universality
#print axioms original_f1_uncontracted_c1
#print axioms pinQuery
#print axioms original_oriented_pin_c1

end Paper6.C1

