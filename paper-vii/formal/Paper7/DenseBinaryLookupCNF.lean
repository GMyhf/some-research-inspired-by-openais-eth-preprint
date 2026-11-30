import Paper7.WeightedCNF
import Paper7.ColorNumerical

/-! A full binary decision tree on the real incident color bits with
a bounded comparison at each leaf. Its NAND compilation counts each
use of a color bit and each table-constant bit. -/
noncomputable section
namespace Paper7.DenseBinaryLookup
open BooleanExpressions FiniteThreshold SharedCircuit DefinitionalCNF
open scoped BigOperators

variable {I : Type}
def choice (i : I) (on off : Expr I) : Expr I :=
  .or (.and (.input i) on) (.and (.not (.input i)) off)

def tree : (d : ℕ) → (Fin d → I) → ((Fin d → Bool) → Expr I) → Expr I
  | 0, _, leaf => leaf Fin.elim0
  | n+1, read, leaf => choice (read 0)
      (tree n (fun i => read i.succ) (fun b => leaf (Fin.cases true b)))
      (tree n (fun i => read i.succ) (fun b => leaf (Fin.cases false b)))

theorem tree_eval (d : ℕ) (read : Fin d → I) (leaf : (Fin d → Bool) → Expr I) (x : I → Bool) :
    (tree d read leaf).eval x = (leaf (x ∘ read)).eval x := by
  induction d with
  | zero => rw [tree,show (Fin.elim0 : Fin 0 → Bool) = x ∘ read from Subsingleton.elim _ _]
  | succ n ih =>
    simp only [tree,choice,Expr.eval,ih]
    cases h : x (read 0) <;> simp only [Bool.false_and,Bool.true_and,Bool.not_true,Bool.not_false,Bool.or_false,Bool.false_or]
    all_goals
      congr 2
      funext j
      exact Fin.cases (by simpa only [Function.comp_apply,Fin.cases_zero] using h.symm) (fun _ => rfl) j

theorem tree_charge (d : ℕ) (read : Fin d → I) (leaf : (Fin d → Bool) → Expr I) (B : ℕ)
    (cap : ∀ k, (leaf k).charge ≤ B) : (tree d read leaf).charge + 10 ≤ (B+10)*2^d := by
  induction d with
  | zero => simpa only [tree,pow_zero,mul_one] using Nat.add_le_add_right (cap Fin.elim0) 10
  | succ n ih =>
    have yes := ih (fun i => read i.succ) (fun k => leaf (Fin.cases true k)) (fun k => cap (Fin.cases true k))
    have no := ih (fun i => read i.succ) (fun k => leaf (Fin.cases false k)) (fun k => cap (Fin.cases false k))
    simp only [tree,choice,Expr.charge,pow_succ]
    rw [← Nat.mul_assoc]
    omega

variable {m n w h : ℕ}
abbrev Input (m n w h : ℕ) := (Fin m × Fin w) ⊕ (Fin n × Fin h)
abbrev Colors (m w : ℕ) := Fin m × Fin w → Bool

def colors : Colors m w ≃ (Fin m → Fin (2^w)) where
  toFun x e := wordEquiv w (fun j => x (e,j))
  invFun x := fun i => (wordEquiv w).symm (x i.1) i.2
  left_inv x := by funext i; exact congrFun ((wordEquiv w).symm_apply_apply _) i.2
  right_inv x := by
    funext i
    exact (wordEquiv w).apply_symm_apply (x i)

variable (d : Fin n → ℕ) (port : (v : Fin n) → Fin (d v) → Fin m)
variable (X : (v : Fin n) → (Fin (d v) → Fin (2^w)) → ℕ)

def localValue (v : Fin n) (x : Colors m w) := X v (fun i => colors x (port v i))

def localTest (v : Fin n) : Expr (Input m n w h) :=
  let edge := fun i : Fin (d v * w) =>
    let p := finProdFinEquiv.symm i
    (Sum.inl (port v p.1,p.2) : Input m n w h)
  tree (d v * w) edge fun key => lessConstant (fun j => .inr (v,j))
    (digits h (X v (fun i => wordEquiv w (fun j => key (finProdFinEquiv (i,j))))))

theorem local_correct (fit : ∀ v row, X v row < 2^h) (v : Fin n) (x : Input m n w h → Bool) :
    (localTest d port X v).eval x = true ↔ number (fun j => x (.inr (v,j))) < localValue d port X v (x ∘ Sum.inl) := by
  unfold localTest
  rw [tree_eval,lessConstant_correct,number_digits _ _ (fit _ _)]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rfl

theorem local_charge (v : Fin n) : (localTest (h:=h) d port X v).charge + 10 ≤ (23*h+11)*(2^w)^(d v) := by
  unfold localTest
  rw [←pow_mul,Nat.mul_comm w (d v)]
  apply tree_charge _ _ _ (23*h+1)
  intro k; rw [lessConstant_charge]

def predicate := all (List.ofFn (localTest (h:=h) d port X))

theorem predicate_correct (fit : ∀ v row, X v row < 2^h) (x : Input m n w h → Bool) :
    (predicate d port X).eval x = true ↔ ∀ v, number (fun j => x (.inr (v,j))) < localValue d port X v (x ∘ Sum.inl) := by
  rw [predicate,all_eval]
  constructor
  · intro h v; exact (local_correct d port X fit v x).mp (h _ (List.mem_ofFn.mpr ⟨v,rfl⟩))
  · intro h e mem; obtain ⟨v,rfl⟩ := List.mem_ofFn.mp mem; exact (local_correct d port X fit v x).mpr (h v)

end Paper7.DenseBinaryLookup
#print axioms Paper7.DenseBinaryLookup.tree_charge
#print axioms Paper7.DenseBinaryLookup.local_correct
