import Paper7.DNNFNiceSemantics
import Paper7.DNNFNiceScope
import Paper7.DNNFCounterexample
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Paper7.DNNFNiceGeometry

/-! A normalized tree-decomposition table compiles to a shared deterministic
DNNF with five gates per bag and row. Compose with witness projection or the
unconditional ordinary-input lower bound. -/

namespace Paper7.DNNF

variable {V W : Type} [DecidableEq V] [DecidableEq W] {N w : ℕ}

theorem Nice.compile_root (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) (valid : T.Valid)
    (empty : T.bag T.root=∅) (x : V→Bool) :
    (T.table hw).dag.sem x (T.table hw).dag.root ↔ T.actual x T.root := by
  have he : (fun _ : T.bag T.root => false)=T.boundary T.root x := by
    funext v
    have hv := v.property
    simp [empty] at hv
  change T.value hw x (entry T.root (T.rowCode hw T.root (fun _ => false)) .result) ↔ _
  rw [he]
  exact T.actual_correct hw valid x T.root

theorem Nice.compile_deterministic (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w)
    (valid : T.Valid) (empty : T.bag T.root=∅) :
    ∃ C : DAG V ((N*2^w)*5), C.Decomp ∧ C.Deterministic ∧
      ∀ x, C.sem x C.root ↔ T.actual x T.root :=
  ⟨(T.table hw).dag,T.table_decomp hw valid,T.table_deterministic hw,T.compile_root hw valid empty⟩

theorem Nice.compile_existential (T : Nice (V⊕W) N) (hw : ∀ i, (T.bag i).card≤w)
    (valid : T.Valid) (empty : T.bag T.root=∅) :
    ∃ C : DAG V ((N*2^w)*5), C.Decomp ∧
      ∀ x, C.sem x C.root ↔ ∃ y : W→Bool, T.actual (Sum.elim x y) T.root := by
  let C := (T.table hw).dag
  have hd := T.table_decomp hw valid
  refine ⟨C.project,C.project_decomp hd,fun x => (C.project_sem hd C.root x).trans ?_⟩
  exact exists_congr (fun y => T.compile_root hw valid empty (Sum.elim x y))

theorem Nice.compile_unique (T : Nice (V⊕W) N) (hw : ∀ i, (T.bag i).card≤w)
    (valid : T.Valid) (empty : T.bag T.root=∅)
    (unique : ∀ (x : V→Bool) (y z : W→Bool),
       T.actual (Sum.elim x y) T.root → T.actual (Sum.elim x z) T.root → y=z) :
    ∃ C : DAG V ((N*2^w)*5), C.Decomp ∧ C.Deterministic ∧
      ∀ x, C.sem x C.root ↔ ∃ y : W→Bool, T.actual (Sum.elim x y) T.root := by
  let C := (T.table hw).dag
  have hsem := T.compile_root hw valid empty
  have hu : UniqueWitness C := fun x y z hy hz => unique x y z ((hsem _).1 hy) ((hsem _).1 hz)
  obtain ⟨P,hd,hdet,hP⟩ := unique_deterministic_projection C (T.table_decomp hw valid) (T.table_deterministic hw) hu
  exact ⟨P,hd,hdet,fun x => (hP x).trans (exists_congr (fun y => hsem (Sum.elim x y)))⟩

/-- No bounded-size, logarithmic-width nice table system can represent the
whole family of true pinned counts even with ambiguous existential witnesses. -/
theorem Counterexample.nice_barrier (m : ℕ) (hm : 0<m) (T : Nice (Fin (n m)⊕W) N)
    (hw : ∀ i, (T.bag i).card≤w) (valid : T.Valid) (empty : T.bag T.root=∅)
    (rep : ∀ x, (∃ y, T.actual (Sum.elim x y) T.root) ↔ PinnedCNF.modelCount (formula m hm x)=1) :
    base^m ≤ 15*(N:ℝ)*2^w+1 := by
  let C := (T.table hw).dag
  have hc : ∀ x, (∃ y, C.sem (Sum.elim x y) C.root) ↔ PinnedCNF.modelCount (formula m hm x)=1 :=
    fun x => (exists_congr fun y => T.compile_root hw valid empty (Sum.elim x y)).trans (rep x)
  have h := exponential m hm C (T.table_decomp hw valid) hc
  push_cast at h
  linarith

theorem Counterexample.nice_width_plus_log (m : ℕ) (hm : 0<m) (T : Nice (Fin (n m)⊕W) N)
    (hw : ∀ i, (T.bag i).card≤w) (valid : T.Valid) (empty : T.bag T.root=∅)
    (rep : ∀ x, (∃ y, T.actual (Sum.elim x y) T.root) ↔ PinnedCNF.modelCount (formula m hm x)=1) :
    (m:ℝ)*Real.log base ≤ (w:ℝ)*Real.log 2 + Real.log (16*((N:ℝ)+1)) := by
  have h₀ := nice_barrier m hm T hw valid empty rep
  have hp : 1≤(2:ℝ)^w := one_le_pow₀ (by norm_num)
  have h : base^m ≤ (2:ℝ)^w*(16*((N:ℝ)+1)) := h₀.trans (by nlinarith [mul_nonneg (show 0≤(N:ℝ) by positivity) (zero_le_one.trans hp)])
  have hbase : 0<base := lt_trans zero_lt_one base_gt
  have logh := Real.log_le_log (pow_pos hbase m) h
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at logh
  exact logh

end Paper7.DNNF

#print axioms Paper7.DNNF.Nice.compile_deterministic
#print axioms Paper7.DNNF.Nice.compile_existential
#print axioms Paper7.DNNF.Nice.compile_unique
#print axioms Paper7.DNNF.Counterexample.nice_width_plus_log
