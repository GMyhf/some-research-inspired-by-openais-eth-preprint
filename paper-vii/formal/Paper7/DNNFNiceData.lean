import Paper7.DNNFGateTable
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Embedding
import Mathlib.Algebra.BigOperators.Fin

/-! Explicit bag tables at a topological list of nice decomposition nodes.
Rows are assignments to named primary variables. A forget step emits those
variables, and a join uses disjoint sets of emitted variables. -/

namespace Paper7.DNNF

variable {V : Type} [DecidableEq V] {N w : ℕ}

inductive BagStep (V I : Type) where
  | leaf
  | pass (child : I)
  | forget (v : V) (child : I)
  | join (left right : I)

structure Nice (V : Type) (N : ℕ) where
  bag : Fin N → Finset V
  enumerate (i : Fin N) : Fin (bag i).card ≃ bag i
  rows (i : Fin N) : Finset (bag i → Bool)
  step (i : Fin N) : BagStep V (Fin i.val)
  root : Fin N

def BagStep.owned (rec : I→Finset V) : BagStep V I → Finset V
  | .leaf => ∅
  | .pass j => rec j
  | .forget v j => insert v (rec j)
  | .join j k => rec j ∪ rec k

def Nice.owned (T : Nice V N) (i : Fin N) : Finset V :=
  (T.step i).owned (fun j => T.owned (down i j))
termination_by i.val
decreasing_by exact j.isLt

def BagStep.accept (rec : I→Prop) : BagStep V I → Prop
  | .leaf => True
  | .pass j => rec j
  | .forget _ j => rec j
  | .join j k => rec j ∧ rec k

def Nice.actual (T : Nice V N) (x : V→Bool) (i : Fin N) : Prop :=
  (fun v : T.bag i => x v.val) ∈ T.rows i ∧ (T.step i).accept (fun j => T.actual x (down i j))
termination_by i.val
decreasing_by exact j.isLt

/-- Local conditions supplied by a well-formed nice decomposition. A pass
can introduce several variables: only the inclusion of the child bag is used. -/
def Nice.Valid (T : Nice V N) : Prop :=
  ∀ i, match T.step i with
  | .leaf => True
  | .pass j => T.bag (down i j) ⊆ T.bag i
  | .forget v j => T.bag (down i j) ⊆ insert v (T.bag i) ∧ v ∉ T.owned (down i j)
  | .join j k => T.bag (down i j) ⊆ T.bag i ∧ T.bag (down i k) ⊆ T.bag i ∧
      Disjoint (T.owned (down i j)) (T.owned (down i k))

abbrev Nice.Row (T : Nice V N) (i : Fin N) := T.bag i → Bool

def Nice.boundary (T : Nice V N) (i : Fin N) (x : V→Bool) : T.Row i := fun v => x v.val

def Nice.rowBits (T : Nice V N) (i : Fin N) : T.Row i ≃ (Fin (T.bag i).card → Fin 2) where
  toFun a j := finTwoEquiv.symm (a (T.enumerate i j))
  invFun a v := finTwoEquiv (a ((T.enumerate i).symm v))
  left_inv a := by funext v; simp
  right_inv a := by funext j; simp

def Nice.rowCode (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) (i : Fin N) :
    T.Row i ↪ Fin (2^w) :=
  ((T.rowBits i).trans finFunctionFinEquiv).toEmbedding.trans
    (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (hw i)))

def Nice.decode (T : Nice V N) (_hw : ∀ i, (T.bag i).card≤w)
    (i : Fin N) (k : Fin (2^w)) : T.Row i :=
  (T.rowBits i).symm (finFunctionFinEquiv.symm
    ⟨k.val % 2^(T.bag i).card,Nat.mod_lt _ (Nat.two_pow_pos _)⟩)

omit [DecidableEq V] in
@[simp] theorem Nice.decode_code (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w)
    (i : Fin N) (a : T.Row i) : T.decode hw i (T.rowCode hw i a)=a := by
  let b := finFunctionFinEquiv (T.rowBits i a)
  have h : (⟨b.val % 2^(T.bag i).card,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2^(T.bag i).card))=b :=
    Fin.ext (Nat.mod_eq_of_lt b.isLt)
  change (T.rowBits i).symm (finFunctionFinEquiv.symm
    ⟨b.val % 2^(T.bag i).card,Nat.mod_lt _ (Nat.two_pow_pos _)⟩) = a
  rw [h]
  simp [b]

def Nice.childRow (T : Nice V N) (i j : Fin N) (a : T.Row i) (b : Bool) : T.Row j :=
  fun k => if h : k.val ∈ T.bag i then a ⟨k.val,h⟩ else b

theorem Nice.child_pass (T : Nice V N) {i j : Fin N} (h : T.bag j ⊆ T.bag i)
    (x : V→Bool) (b : Bool) :
    T.childRow i j (T.boundary i x) b=T.boundary j x := by
  funext u
  simp [childRow,boundary,h u.property]

theorem Nice.child_forget (T : Nice V N) {i j : Fin N} {v : V}
    (h : T.bag j ⊆ insert v (T.bag i)) (x : V→Bool) :
    T.childRow i j (T.boundary i x) (x v)=T.boundary j x := by
  funext u
  by_cases mem : u.val∈T.bag i
  · simp [childRow,boundary,mem]
  · have eq := (Finset.mem_insert.mp (h u.property)).resolve_right mem
    simp [childRow,boundary,eq]

end Paper7.DNNF
