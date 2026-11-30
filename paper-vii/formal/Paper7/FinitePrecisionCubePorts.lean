import Paper7.FinitePrecisionCubeExpressions
import Paper7.FinitePrecisionHamiltonianValues

/-! Constant signed range for every subexpression on the Boolean cube in
the Hamiltonian local-factor family. Each cloned variable has an incident
cycle position, including the root representing any unused input. -/

namespace Paper7.CubePorts
open TreeDescent FiniteArithmetic IntegerTerms IntegerPorts IntegerGrid PortPolynomial
  PortTableCircuit DefinitionalCNF CNFCloning CubeExpressions
open scoped BigOperators Classical

variable {V:Type} [Fintype V] (F:CNF V) (U:V→Bool→ℤ) (y:Position F→Bool)

omit [Fintype V] in
theorem marker_value (e:Position F) (b:Bool) :
    (BooleanPortCircuit.marker F e b).value (inputs F U (bpoint F y))=if b=y e then 1 else 0 := by
  cases b <;> cases h:y e <;> simp [BooleanPortCircuit.marker,Expr.value,Op.eval,Wire.eval,inputs,bpoint,h]

omit [Fintype V] in
theorem marker_safe (e:Position F) (b:Bool) :
    Values (inputs F U (bpoint F y)) 1 (BooleanPortCircuit.marker F e b) := by
  cases b <;> cases h:y e <;>
    norm_num [BooleanPortCircuit.marker,Values,Expr.value,Op.eval,Wire.eval,inputs,bpoint,h]

omit [Fintype V] in
theorem entry_safe (hu:∀v b,|U v b|≤1) (v:V) (t:Port (owner F) v→Bool) (p:Port (owner F) v) :
    Values (inputs F U (bpoint F y)) 1 (BooleanPortCircuit.sourceEntry F v t) := by
  apply CubeExpressions.mul
  · change |BooleanTop.sign (R:=ℤ) t|≤1;exact (fits_signed t).le
  · apply single _ _ ?_ (t p) ?_
    · intro b;split_ifs
      · exact hu v b
      · change |(0:ℤ)|≤1;norm_num
    · intro b h
      rw [if_neg (fun H=>h (H p).symm)]
      rfl

omit [Fintype V] in
theorem left_local (hu:∀v b,|U v b|≤1) (v:V) (p:Port (owner F) v) :
    Values (inputs F U (bpoint F y)) 1 (localExpr (owner F) v
      (BooleanPortCircuit.sourceEntry F v) (BooleanPortCircuit.marker F)) :=
  local_safe _ _ _ y (marker_safe F U y) (marker_value F U y) v _ (fun a=>entry_safe F U y hu v a p)

theorem whole (hu:∀v b,|U v b|≤1) (active:∀v,Nonempty (Port (owner F) v)) :
    Values (inputs F U (bpoint F y)) 1 (BooleanPortCircuit.expr F) := by
  apply CubeExpressions.mul
  · apply side_safe _ _ _ y (marker_safe F U y) (marker_value F U y)
    intro v t;obtain ⟨p⟩:=active v;exact entry_safe F U y hu v t p
  · apply side_safe _ _ _ y (marker_safe F U y) (marker_value F U y)
    intro c t
    exact IntegerPorts.clause F 1 le_rfl c t

theorem clone_active (c:Clone F) : Nonempty (Port (owner (encode F)) c) := by
  apply Fintype.card_pos_iff.mp
  rw [CNFPortNetwork.variable_port_card,CNFCloning.encode,occurrences_append,cycle_occurrences];omega

open HamiltonianValues WordSimulation IntegerCircuit BinaryPanel
variable {N:ℕ} (G:Fin N→Fin N→Bool) (root:Fin N)

theorem cube (X:Arc N→ℤ) (hx:∀e,|X e|≤1) (y:Mark G root→Bool) :
    Values (inputs (F:=HamiltonianValues.F G root) (HamiltonianPorts.weights G root X)
      (bpoint (HamiltonianValues.F G root) y)) 1 (BooleanPortCircuit.expr (HamiltonianValues.F G root)) := by
  apply whole
  · intro v b
    simpa using weight_fit G root X 0 (fun e=>by simpa using hx e) v b
  · exact clone_active _

theorem two_bits (X:Arc N→ℤ) (hx:∀e,|X e|≤1) (y:Mark G root→Bool) :
    let f:=HamiltonianValues.F G root
    let z:=bpoint f y
    let p:=compile 2 (boolean G root)
    p.gates≤2+270*boolPrice f ∧
    (bitWord (fun j=>p.run (words 2 (Sum.elim z X)) ((),j))).toInt=
      MvPolynomial.eval z (HamiltonianPorts.markerPolynomial G root X) := by
  let f:=HamiltonianValues.F G root
  let z:=bpoint f y
  have h:=cube G root X hx y
  have val:|(boolean G root).run (Sum.elim z X) ()|≤(2:ℤ)^0:=by
    change |(BooleanPortCircuit.expr f).compile.run ((wire G root).run _) ()|≤_
    rw [front,Expr.compile_value,pow_zero];exact top _ _ h
  have ar:=HamiltonianPorts.local_arity G root
  have price:(boolean G root).gates≤boolPrice f:=by
    rw [Paper7.HamiltonianValues.boolean,Circuit.gates,Paper7.HamiltonianValues.wire,WeightedPortWiring.cost,zero_add]
    exact BooleanPortCircuit.cost f ar.1 ar.2
  refine ⟨(IntegerCircuit.cost _).trans ?_,(IntegerCircuit.signed _ _ () _ val).trans (boolean_run G root X z)⟩
  change 2+(HamiltonianValues.boolean G root).gates*270≤2+270*boolPrice f
  rw [Nat.mul_comm 270];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ price) _

#print axioms whole
#print axioms cube
#print axioms two_bits
end Paper7.CubePorts
