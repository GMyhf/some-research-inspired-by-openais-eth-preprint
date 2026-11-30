import Paper7.ExternalBalancedProfiles
import Paper7.ExternalBalancedAncestors
import Paper7.AlgebraBinaryHomogenize

/-! Each fixed-size coefficient target lies in the closure of one stratum
of actual programs sharing the same retained-degree counts. Its slot image
lies in the closure of the corresponding positive-rank cut sums. -/

noncomputable section

namespace Paper7.BalancedFactors.Profiles

open Finset MvPolynomial EuclideanCuts SharedCircuit
open scoped BigOperators Classical

variable {V E K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Field K]

abbrev Shape (d N : ℕ) := mid d → Fin (N+1)

def shape {I G : Type} {d n N : ℕ} (hd : 2 ≤ d) (hn : n ≤ N) (prog : SLP I K n)
    (x : I → Poly G K) (out : Fin n) : Shape d N :=
  fun j => ⟨Gates.count prog x out hd j,Nat.lt_succ_of_le ((Gates.count_le prog x out hd j).trans hn)⟩

def sourceStratum (p : E → Bool → V) (q : E → ℕ) (hd : 2 ≤ Fintype.card V) (N : ℕ)
    (m : Shape (Fintype.card V) N) : Set (Exponents (SlotVar p q) (Fintype.card V) → K) :=
  {T | ∃ n, ∃ hn : n ≤ N, ∃ prog : SLP (AffineLeaf (SlotVar p q) K) K n, ∃ out : Fin n,
    T = coefficients (Fintype.card V) (values prog Subtype.val out) ∧ m = shape hd hn prog Subtype.val out}

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem covers_outputs (p : E → Bool → V) (q : E → ℕ) (hd : 2 ≤ Fintype.card V) (N : ℕ)
    (T : Exponents (SlotVar p q) (Fintype.card V) → K)
    (actual : T ∈ outputs (SlotVar p q) K (Fintype.card V) N) :
    ∃ m, T ∈ sourceStratum p q hd N m := by
  obtain ⟨n,hn,prog,out,rfl⟩ := actual
  exact ⟨shape hd hn prog Subtype.val out,n,hn,prog,out,rfl,rfl⟩

theorem source_slots (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e)
    (hd : 2 ≤ Fintype.card V) (N : ℕ) (m : Shape (Fintype.card V) N)
    (T : Exponents (SlotVar p q) (Fintype.card V) → K) (source : T ∈ sourceStratum p q hd N m) :
    T ∘ slotIndex p q ∈ stratum p q (fun j => (m j).val) := by
  obtain ⟨n,hn,prog,out,rfl,rfl⟩ := source
  have h := ranks p q hq (Gates.collection prog Subtype.val out hd)
  rw [Gates.collection_value prog Subtype.val out hd Subtype.property] at h
  have same : coefficients (Fintype.card V) (values prog Subtype.val out) ∘ slotIndex p q =
      coefficientTensor p q (homogeneousComponent (Fintype.card V) (values prog Subtype.val out)) := by
    funext z
    simp only [coefficients,Function.comp_apply,slotIndex,coefficientTensor,coeff_homogeneousComponent,
      selection_degree,card_univ,ite_true]
  rw [same]
  exact h

/-- For a syntactically homogeneous original register circuit, one exact
rank-per-cut allocation uses at most its original total of gates and used
leaves, with every occurrence of a shared predecessor kept as a wire. -/
theorem original_homogeneous_ranks (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e)
    (hd : 2 ≤ Fintype.card V) {n : ℕ} (P : SLP (AffineLeaf (SlotVar p q) K) K n) (out : Fin n)
    (degree : Fin n → ℕ) (valid : Syntactic.typed Subtype.val P degree) :
    (∑ j, Gates.count P Subtype.val out hd j ≤ n) ∧
    coefficients (Fintype.card V) (values P Subtype.val out) ∘ slotIndex p q ∈
      stratum p q (Gates.count P Subtype.val out hd) := by
  refine ⟨Syntactic.total hd P Subtype.val out degree valid,?_⟩
  exact source_slots p q hq hd n (shape hd (le_refl n) P Subtype.val out) _
    ⟨n,le_rfl,P,out,rfl,rfl⟩

/-- Only ancestors of the output must carry legal syntactic degrees. The
sum of ranks counts distinct gates and leaves in the actual ancestor set. -/
theorem original_through_output_ranks (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e)
    (hd : 2 ≤ Fintype.card V) {n : ℕ} (P : SLP (AffineLeaf (SlotVar p q) K) K n) (out : Fin n)
    (degree : Fin n → ℕ) (valid : Syntactic.Output.typedThrough Subtype.val P {out} degree) :
    ∃ m : mid (Fintype.card V) → ℕ, (∑ j, m j ≤ (Syntactic.Output.used P {out}).card) ∧
      coefficients (Fintype.card V) (values P Subtype.val out) ∘ slotIndex p q ∈ stratum p q m := by
  let retained := Syntactic.Output.trim P {out}
  have slots := (original_homogeneous_ranks p q hq hd retained out degree
    (Syntactic.Output.typed_trim P Subtype.val {out} degree valid)).2
  have output : values retained Subtype.val out = values P Subtype.val out :=
    Syntactic.Output.trim_value P Subtype.val {out} out (mem_singleton_self out)
  rw [output] at slots
  exact ⟨_,Syntactic.Output.through_count P Subtype.val out hd degree valid,slots⟩

theorem one_source_stratum (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e)
    (hd : 2 ≤ Fintype.card V) (N : ℕ) (T : Exponents (SlotVar p q) (Fintype.card V) → K)
    (border : Border (outputs (SlotVar p q) K (Fintype.card V) N) T) :
    ∃ m : Shape (Fintype.card V) N, Border (sourceStratum p q hd N m) T ∧
      Border (stratum p q (fun j => (m j).val)) (T ∘ slotIndex p q) := by
  obtain ⟨m,hm⟩ := finite_alternative (sourceStratum p q hd N) _ T (covers_outputs p q hd N) border
  exact ⟨m,hm,border_reindex _ _ _ _ (source_slots p q hq hd N m) hm⟩

namespace BinarySource

variable {A : Type} {n : ℕ} (prog : Program (Node A) n) (out : Ref A n)

/-- The final public output may be either a free leaf or an existing gate. -/
def program : SLP A K ((BalancedFactors.compile (K := K) prog).size+1) :=
  (BalancedFactors.compile (K := K) prog).slp.push (match out with | .leaf a => .input a | .gate _ => .constant 0)

def outlet : Fin ((BalancedFactors.compile (K := K) prog).size+1) :=
  match out with | .leaf _ => 0 | .gate i => ((BalancedFactors.compile (K := K) prog).keep i).succ

theorem original {G : Type} (x : A → Poly G K) :
    values (program prog out) x (outlet prog out) = out.value x (prog.run (Node.value x)) := by
  cases out with
  | leaf a => rfl
  | gate i => exact BalancedFactors.compile_value prog x i

end BinarySource

def binaryShape {I G : Type} {n d s : ℕ} (hd : 2 ≤ d) (hn : n ≤ s)
    (prog : Program (Node I) n) (out : Ref I n) (x : I → Poly G K) : Shape d (3*s+1) :=
  shape hd (by rw [BalancedFactors.compile_size]; omega) (BinarySource.program prog out) x (BinarySource.outlet prog out)

/-- The actual source's simultaneous degree registers are computable by a
shared binary DAG before the reverse pass. Both bounds use the original
gate count and the same retained-degree vector. -/
theorem binary_costs {G : Type} {d n s : ℕ} (hd : 2 ≤ d) (hn : n ≤ s)
    (prog : Program (Node (AffineLeaf G K)) n) (out : Ref (AffineLeaf G K) n) :
    BinarySharing.Known (fun z : Fin n × Fin (d+1) =>
      homogeneousComponent z.2.val (prog.run (Node.value Subtype.val) z.1)) (2*n*(d+1)^2) ∧
    ∑ j, (binaryShape hd hn prog out Subtype.val j).val ≤ (3*s+1)*(d+1) := by
  constructor
  · have h := homogeneous_registers (fun i : G => (X i : Poly G K)) (by intro i; simp) d prog
    change BinarySharing.Known (fun z : Fin n × Fin (d+1) => eval₂Hom C X
      (homogeneousComponent z.2.val (prog.run (Node.value Subtype.val) z.1))) _ at h
    simpa using h
  · apply (Gates.total_count (BinarySource.program (K := K) prog out) Subtype.val
      (BinarySource.outlet (K := K) prog out) hd).trans
    apply Nat.mul_le_mul_right
    rw [BalancedFactors.compile_size]
    omega

/-- The single selected homogeneous output also has an explicit indexed
register DAG, including its used leaves. The register count charges two
possible free leaf references per binary gate and the final output. -/
theorem homogeneous_source_size {G : Type} {d n : ℕ} (hd : 2 ≤ d)
    (prog : Program (Node (AffineLeaf G K)) n) (out : Ref (AffineLeaf G K) n) :
    ∃ (N : ℕ) (_ : N ≤ 6*n*(d+1)^2+1) (Q : SLP (AffineLeaf G K) K N) (z : Fin N),
      values Q Subtype.val z = homogeneousComponent d (out.value Subtype.val (prog.run (Node.value Subtype.val))) := by
  obtain ⟨t,bound,P,r,registers⟩ := (binary_costs hd (le_refl n) prog out).1
  have output : ∃ o : Ref (AffineLeaf G K) t, o.value Subtype.val (P.run (Node.value Subtype.val)) =
      homogeneousComponent d (out.value Subtype.val (prog.run (Node.value Subtype.val))) := by
    cases out with
    | gate i => exact ⟨r (i,⟨d,by omega⟩),registers (i,⟨d,by omega⟩)⟩
    | leaf a =>
      refine ⟨.leaf ⟨0,by simp⟩,?_⟩
      exact (homogeneousComponent_eq_zero d a.val (a.property.trans_lt (by omega))).symm
  obtain ⟨o,ho⟩ := output
  refine ⟨_,?_,BinarySource.program (K := K) P o,BinarySource.outlet (K := K) P o,
    (BinarySource.original P o Subtype.val).trans ho⟩
  rw [BalancedFactors.compile_size]
  nlinarith

def binarySourceStratum (p : E → Bool → V) (q : E → ℕ) (hd : 2 ≤ Fintype.card V) (s : ℕ)
    (m : Shape (Fintype.card V) (3*s+1)) : Set (Exponents (SlotVar p q) (Fintype.card V) → K) :=
  {T | ∃ n, ∃ hn : n ≤ s, ∃ prog : Program (Node (AffineLeaf (SlotVar p q) K)) n, ∃ out : Ref _ n,
    T = coefficients (Fintype.card V) (out.value Subtype.val (prog.run (Node.value Subtype.val))) ∧
      m = binaryShape hd hn prog out Subtype.val}

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem binary_source_slots (p : E → Bool → V) (q : E → ℕ) (hd : 2 ≤ Fintype.card V)
    (s : ℕ) (m : Shape (Fintype.card V) (3*s+1)) : binarySourceStratum (K := K) p q hd s m ⊆
      sourceStratum p q hd (3*s+1) m := by
  rintro _ ⟨n,hn,prog,out,rfl,rfl⟩
  exact ⟨_,by rw [BalancedFactors.compile_size]; omega,BinarySource.program prog out,
    BinarySource.outlet prog out,congrArg _ (BinarySource.original prog out Subtype.val).symm,rfl⟩

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A nonempty coefficient border forces one genuine original program
with the selected counts, so its total count bound still applies to the
entire chosen stratum. -/
theorem represented_vector (p : E → Bool → V) (q : E → ℕ) (hd : 2 ≤ Fintype.card V)
    (s : ℕ) (m : Shape (Fintype.card V) (3*s+1)) (T : Exponents (SlotVar p q) (Fintype.card V) → K)
    (h : Border (binarySourceStratum p q hd s m) T) :
    (∃ n, ∃ hn : n ≤ s, ∃ prog : Program (Node (AffineLeaf (SlotVar p q) K)) n,
      ∃ out : Ref _ n, m = binaryShape hd hn prog out Subtype.val) ∧
    ∑ j, (m j).val ≤ (3*s+1)*(Fintype.card V+1) := by
  have occupied : (binarySourceStratum (K := K) p q hd s m).Nonempty := by
    by_contra empty
    have falseAt := h 1 (fun t ht => (empty ⟨t,ht⟩).elim)
    simp at falseAt
  obtain ⟨_,n,hn,prog,out,_,rfl⟩ := occupied
  exact ⟨⟨n,hn,prog,out,rfl⟩,(binary_costs hd hn prog out).2⟩

theorem binary_stratum (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e)
    (hd : 2 ≤ Fintype.card V) (s : ℕ) (T : Exponents (SlotVar p q) (Fintype.card V) → K)
    (border : Border (binaryOutputs (SlotVar p q) K (Fintype.card V) s) T) :
    ∃ m : Shape (Fintype.card V) (3*s+1), Border (binarySourceStratum p q hd s m) T ∧
      Border (stratum p q (fun j => (m j).val)) (T ∘ slotIndex p q) := by
  have covered (t : Exponents (SlotVar p q) (Fintype.card V) → K)
      (ht : t ∈ binaryOutputs (SlotVar p q) K (Fintype.card V) s) : ∃ m, t ∈ binarySourceStratum p q hd s m := by
    obtain ⟨n,hn,prog,out,rfl⟩ := ht
    exact ⟨binaryShape hd hn prog out Subtype.val,n,hn,prog,out,rfl,rfl⟩
  obtain ⟨m,hm⟩ := finite_alternative (binarySourceStratum p q hd s) _ T covered border
  exact ⟨m,hm,border_reindex _ _ _ _ (fun t h => source_slots p q hq hd _ m t (binary_source_slots p q hd s m h)) hm⟩

#print axioms covers_outputs
#print axioms source_slots
#print axioms original_homogeneous_ranks
#print axioms original_through_output_ranks
#print axioms one_source_stratum
#print axioms BinarySource.original
#print axioms binary_costs
#print axioms homogeneous_source_size
#print axioms represented_vector
#print axioms binary_stratum

end Paper7.BalancedFactors.Profiles
