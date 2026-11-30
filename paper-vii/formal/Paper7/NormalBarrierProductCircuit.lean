import Paper7.NormalBarrierFieldInformation
import Paper7.WeightedCNF
import Paper7.FinitePrecisionIndexedNand

/-! Explicit DNF gates for the adversaries in NB4b. Input instructions,
constant instructions, and NANDs all count. The truth-table scanner visits
every Boolean address exactly once. The sparse formula only emits minterms
for the addresses at which the supplied table is nonzero. -/

namespace Paper7.NormalBarrier.ProductCircuit

open BooleanExpressions SharedCircuit Minimax FieldProbe

variable {I : Type}

/-- A concrete coordinate-ordered traversal, including the empty address. -/
def words : (n : ℕ) → List (Word n)
  | 0 => [Fin.elim0]
  | n+1 => (words n).map (Fin.cons false) ++ (words n).map (Fin.cons true)

theorem words_length (n : ℕ) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih,pow_succ]; omega

theorem words_mem (n : ℕ) (x : Word n) : x ∈ words n := by
  induction n with
  | zero =>
    have eq : x = Fin.elim0 := funext (fun i => Fin.elim0 i)
    simp [words,eq]
  | succ n ih =>
    have eq : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    have rest := ih (Fin.tail x)
    cases v : x 0
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨Fin.tail x,rest,v ▸ eq⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨Fin.tail x,rest,v ▸ eq⟩)

theorem words_nodup (n : ℕ) : (words n).Nodup := by
  have full : (words n).toFinset = Finset.univ :=
    Finset.ext (fun x => by simp [words_mem])
  have card : (words n).toFinset.card = (words n).length := by
    rw [full,words_length]
    simp [Word]
  exact Multiset.coe_nodup.mp ((Multiset.toFinset_card_eq_card_iff_nodup
    (m := (words n : Multiset (Word n)))).mp card)

def accepted (a : Table b) : List (Word b) :=
  (words b).filter (fun u => decide (a u ≠ 0))

theorem accepted_mem (a : Table b) (x : Word b) : x ∈ accepted a ↔ a x ≠ 0 := by
  simp [accepted,words_mem]

theorem accepted_size (a : Table b) : (accepted a).length = (support a).card := by
  have eq : (accepted a).toFinset = support a := by
    ext u; simp [support,accepted_mem]
  have nd : (accepted a).Nodup := (words_nodup b).filter _
  exact (List.toFinset_card_of_nodup nd).symm.trans (congrArg Finset.card eq)

theorem sum_cost {α : Type} (L : List α) (f : α → ℕ) (bound : ℕ)
    (h : ∀ z ∈ L, f z ≤ bound) : (L.map f).sum ≤ L.length*bound := by
  induction L with
  | nil => simp
  | cons z zs ih =>
    have l := h z (by simp)
    have r := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

def minterm (addr : Fin b → I) (u : Word b) : Expr I :=
  all (List.ofFn (fun i => WeightedCNF.literalExpr (addr i,u i)))

theorem minterm_value (addr : Fin b → I) (u : Word b) (x : I → Bool) :
    (minterm addr u).eval x = true ↔ x ∘ addr = u := by
  have literal (i : Fin b) : (WeightedCNF.literalExpr (addr i,u i)).eval x = true ↔ x (addr i) = u i := by
    cases ub : u i <;> cases xb : x (addr i) <;> simp [WeightedCNF.literalExpr, Expr.eval, xb]
  rw [minterm,all_eval]
  constructor
  · intro h; funext i
    exact (literal i).mp (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro h E hE
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hE
    exact (literal i).mpr (congrFun h i)

theorem minterm_cost (addr : Fin b → I) (u : Word b) : (minterm addr u).charge ≤ 4*b+1 := by
  let rows := List.ofFn (fun i => WeightedCNF.literalExpr (addr i,u i))
  have bound := sum_cost rows Expr.charge 2 (by
    intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact WeightedCNF.literalExpr_charge _)
  have size : rows.length = b := List.length_ofFn
  change (all rows).charge ≤ _
  rw [all_charge,size]
  rw [size] at bound
  omega

def dnf (addr : Fin b → I) : List (Word b) → Expr I
  | [] => .constant false
  | u::rest => .or (minterm addr u) (dnf addr rest)

theorem dnf_value (addr : Fin b → I) (rows : List (Word b)) (x : I → Bool) :
    (dnf addr rows).eval x = true ↔ x ∘ addr ∈ rows := by
  induction rows with
  | nil => simp [dnf,Expr.eval]
  | cons u rest ih => simp [dnf,Expr.eval,minterm_value,ih]

theorem dnf_cost (addr : Fin b → I) (rows : List (Word b)) :
    (dnf addr rows).charge ≤ rows.length * (4*b+4)+1 := by
  induction rows with
  | nil => simp [dnf,Expr.charge]
  | cons a rest ih =>
    have h := minterm_cost addr a
    change (minterm addr a).charge + (dnf addr rest).charge + 3 ≤ (rest.length+1)*(4*b+4)+1
    rw [Nat.succ_mul]
    omega

def table (addr : Fin b → I) (a : Table b) := dnf addr (accepted a)

theorem table_value (addr : Fin b → I) (a : Table b) (x : I → Bool) :
    (table addr a).eval x = true ↔ a (x ∘ addr) ≠ 0 :=
  (dnf_value _ _ _).trans (accepted_mem _ _)

theorem table_cost (addr : Fin b → I) (a : Table b) :
    (table addr a).charge ≤ (support a).card * (4*b+4)+1 := by
  simpa only [table,accepted_size] using dnf_cost addr (accepted a)

theorem dense_cost (addr : Fin b → I) (a : Table b) :
    (table addr a).charge ≤ 2^b*(4*b+4)+1 := by
  apply (table_cost addr a).trans
  have cap : (support a).card ≤ 2^b := by
    simpa [Word,Fintype.card_fun] using Finset.card_le_univ (support a)
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) _

/-- A sparse information-theoretic collision realized by an actual small
NAND circuit on w independent original bits for precisely the given queries. -/
theorem sparse_adversary {K : Type} [Fintype K] [Field K] [CharP K 2]
    (q : List (Word w → K)) (e : ℕ) (size : Fintype.card K = 2^e)
    (short : e*q.length < 2^w) :
    ∃ (a : Table w) (n : ℕ) (p : Program (BoolGate (Fin w)) n) (out : Fin n),
      (∃ u, a u ≠ 0) ∧ (support a).card ≤ e*q.length+1 ∧
      (∀ g ∈ q, linearRead g a = 0) ∧ n ≤ (e*q.length+1)*(4*w+4)+1 ∧
      ∀ x, p.run (BoolGate.interpret x) out = true ↔ a x ≠ 0 := by
  obtain ⟨a,hit,sparse,invisible⟩ := sparse_collision q e size
    (by simpa [Word,Fintype.card_fun] using short)
  obtain ⟨n,p,o,count,correct⟩ := expression_circuit (table id a)
  refine ⟨a,n,p,o,hit,sparse,invisible,?_,?_⟩
  · rw [count]
    exact (table_cost _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ sparse) _)
  · intro x; rw [correct]; exact table_value _ _ _

end Paper7.NormalBarrier.ProductCircuit

#print axioms Paper7.NormalBarrier.ProductCircuit.table_value
#print axioms Paper7.NormalBarrier.ProductCircuit.table_cost
#print axioms Paper7.NormalBarrier.ProductCircuit.sparse_adversary
