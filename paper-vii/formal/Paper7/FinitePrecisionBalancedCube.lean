import Paper7.FinitePrecisionCubePorts
import Paper7.NormalFormFormulas

/-! One balanced, independent-input Hamiltonian expression simultaneously
has logarithmic depth and signed range one at every arithmetic node. -/

namespace Paper7.BalancedCube
open TreeDescent FiniteArithmetic IntegerTerms CubeExpressions CubePorts IntegerPorts
  IntegerGrid PortTableCircuit PortPolynomial DefinitionalCNF CNFCloning FormulaSubstitution
open scoped Classical
variable {I J:Type} (x:I→ℤ)

theorem tree (h:ℕ) (f:(Fin h→Bool)→Expr ℤ I) (hf:∀b,Values x 1 (f b)) :
    Values x 1 (BalancedProduct.tree h f) := by
  induction h with
  | zero=>exact hf Fin.elim0
  | succ h ih=>
    exact CubeExpressions.mul x _ _
      (ih _ (fun b=>hf (Fin.cons false b))) (ih _ (fun b=>hf (Fin.cons true b)))

theorem product [Fintype J] (f:J→Expr ℤ I) (hf:∀j,Values x 1 (f j)) :
    Values x 1 (BalancedProduct.product f) := by
  apply tree
  intro b
  unfold BalancedProduct.leaf
  split
  · exact hf _
  · change |(1:ℤ)|≤1;norm_num

theorem wire_value (w:J→Wire ℤ I) (e:Expr ℤ J) :
    (replace (FormulaSubstitution.wire w) e).value x=e.value (fun i=>(w i).eval x) := by
  induction e with
  | atom t=>cases t <;> rfl
  | binary o a b ha hb=>simp only [replace,Expr.value,ha,hb]

theorem wire_values (w:J→Wire ℤ I) (e:Expr ℤ J) (A:ℤ) :
    Values x A (replace (FormulaSubstitution.wire w) e) ↔ Values (fun i=>(w i).eval x) A e := by
  induction e with
  | atom t=>cases t <;> rfl
  | binary o a b ha hb=>
    change (|((replace (FormulaSubstitution.wire w) (.binary o a b)).value x)|≤_ ∧ _ ∧ _) ↔ _
    rw [wire_value,ha,hb];rfl

variable {V:Type} [Fintype V] (F:CNF V) (U:V→Bool→ℤ) (y:Position F→Bool)

theorem all_local (hu:∀v b,|U v b|≤1) (active:∀v,Nonempty (Port (owner F) v)) :
    Values (inputs F U (bpoint F y)) 1 (BalancedPorts.boolean F) := by
  apply product
  intro i
  cases i with
  | inl v=>obtain ⟨p⟩:=active v;exact left_local F U y hu v p
  | inr c=>
    exact local_safe _ _ _ y (marker_safe F U y) (marker_value F U y) c _
      (fun t=>IntegerPorts.clause F 1 le_rfl c t)

open HamiltonianValues
variable {N:ℕ} (G:Fin N→Fin N→Bool) (root:Fin N)

theorem combined (X:Arc N→ℤ) (hx:∀e,|X e|≤1) (y:Mark G root→Bool) :
    let e:=NormalFormFormulas.boolean (K:=ℤ) G root
    let f:=HamiltonianValues.F G root
    Values (Sum.elim (bpoint f y) X) 1 e ∧
      e.ops+1≤226*(Fintype.card (HamiltonianPorts.Variables G root)+f.length+1) ∧
      BalancedProduct.depth e≤Nat.clog 2 (Fintype.card (HamiltonianPorts.Variables G root)+f.length)+112 := by
  refine ⟨?_,NormalFormFormulas.boolean_size G root,NormalFormFormulas.boolean_depth G root⟩
  dsimp only [NormalFormFormulas.boolean]
  rw [wire_values]
  change Values ((HamiltonianValues.wire G root).run _) 1 _
  rw [front]
  apply all_local
  · intro v b;simpa using weight_fit G root X 0 (fun e=>by simpa using hx e) v b
  · exact clone_active _

#print axioms combined
end Paper7.BalancedCube
