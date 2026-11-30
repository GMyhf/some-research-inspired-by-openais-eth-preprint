import Paper7.FinitePrecisionGridHeights

/-! Verify every literal of the actual Boolean and grid port expressions,
including signed coefficients, an isolated source bit and an empty clause. -/

namespace Paper7.IntegerPorts

open IntegerTerms IntegerGrid TreeDescent FiniteArithmetic PortPolynomial PortTableCircuit
  DefinitionalCNF CNFCloning
open scoped BigOperators Classical

variable {V:Type} [Fintype V] (F:CNF V) (U:V→Bool→ℤ) (z:Position F→ℤ)

def inputs : BooleanPortCircuit.Input F→ℤ := Sum.elim (fun q=>U q.1 q.2) z
def augmented (k:ℕ) : GridCNFCircuit.Augmented F→ℤ := Sum.elim (inputs F U z) (fun e=>(z e)^(k-2))

variable (A:ℤ) (one:1≤A) (hu:∀v b,|U v b|≤A) (hz:∀e,|z e|≤A)

include one in
omit [Fintype V] in
theorem clause (c:Fin F.length) (t:Port (CNFPortNetwork.clauseEnd F) c→Bool) :
    |CNFPortNetwork.clauseTable (R:=ℤ) F c t|≤A := by
  unfold CNFPortNetwork.clauseTable;split <;> simp <;> omega

include one hu in
omit [Fintype V] in
theorem boolean_source (v:V) (t:Port (owner F) v→Bool) :
    Leaves (inputs F U z) A (BooleanPortCircuit.sourceEntry F v t) := by
  refine ⟨?_,sum_list _ _ (by omega) _ (fun b=>?_)⟩
  · change |BooleanTop.sign t|≤A
    rw [fits_signed];exact one
  · split_ifs
    · exact hu v b
    · change |(0:ℤ)|≤A;simp only [abs_zero];omega

include one hz in
omit [Fintype V] in
theorem boolean_marker (e:Position F) (b:Bool) :
    Leaves (inputs F U z) A (BooleanPortCircuit.marker F e b) := by
  cases b with
  | true=>exact hz e
  | false=>
    change |(1:ℤ)|≤A ∧ |(-1:ℤ)|≤A ∧ |z e|≤A
    simpa using And.intro one (And.intro one (hz e))

include one hu hz in
theorem boolean :
    Leaves (inputs F U z) A (BooleanPortCircuit.expr F) := by
  constructor
  · exact side_leaves _ _ _ _ _ one (boolean_source F U z A one hu) (boolean_marker F U z A one hz)
  · exact side_leaves _ _ _ _ _ one (fun c t=>clause F A one c t) (boolean_marker F U z A one hz)

variable (k:ℕ) (c:ℤ) (hc:|c|≤A) (hp:∀e,|(z e)^(k-2)|≤A)

include one hu in
omit [Fintype V] in
theorem grid_source (v:V) (t:Port (owner F) v→Bool) :
    Leaves (augmented F U z k) A (GridCNFCircuit.sourceEntry F v t) := by
  apply sum_list _ _ (by omega)
  intro b;split_ifs
  · exact hu v b
  · change |(0:ℤ)|≤A;simp only [abs_zero];omega

omit [Fintype V] in
include one hz in
theorem grid_left (e:Position F) (b:Bool) :
    Leaves (augmented F U z k) A (GridCNFCircuit.left F e b) := by
  cases b with
  | true=>exact hz e
  | false=>change |(1:ℤ)|≤A;simpa using one

omit [Fintype V] in
include hz hp hc in
theorem grid_right (e:Position F) (b:Bool) :
    Leaves (augmented F U z k) A (GridCNFCircuit.right F c e b) := by
  cases b with
  | true=>exact hp e
  | false=>exact ⟨hp e,hz e,hc⟩

include one hu hz hp hc in
theorem grid : Leaves (augmented F U z k) A (GridCNFCircuit.expr F c) := by
  constructor
  · exact side_leaves _ _ _ _ _ one (grid_source F U z A one hu k) (grid_left F U z A one hz k)
  · exact side_leaves _ _ _ _ _ one (fun j t=>clause F A one j t) (grid_right F U z A hz k c hc hp)

#print axioms boolean
#print axioms grid

end Paper7.IntegerPorts
