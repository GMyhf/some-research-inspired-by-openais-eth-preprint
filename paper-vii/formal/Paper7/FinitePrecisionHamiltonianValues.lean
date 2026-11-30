import Paper7.FinitePrecisionGridEvaluation
import Paper7.HamiltonianNormalCircuits

/-! Actual ordered-integer-grid evaluations for the original Hamiltonian
examples, with the independent arc weights supplied as binary inputs. -/

namespace Paper7.HamiltonianValues

open IntegerPorts IntegerGrid IntegerCircuit BinaryPanel TreeDescent WordSimulation
  DefinitionalCNF CNFCloning PermanentEncoding
open scoped BigOperators Classical
variable {N:ℕ} (G:Fin N→Fin N→Bool) (root:Fin N)

noncomputable abbrev F :=HamiltonianPorts.formula G root
abbrev Mark :=Position (F G root)
abbrev Arc (N:ℕ):=Fin N×Fin N

noncomputable def wire : Circuit ℤ (Mark G root⊕Arc N) ((HamiltonianPorts.Variables G root×Bool)⊕Mark G root) :=
  WeightedPortWiring.circuit (HamiltonianPorts.mark G root) (fun e:Edge G=>e.val)

noncomputable def boolean : Circuit ℤ (Mark G root⊕Arc N) Unit :=
  .seq (wire G root) (BooleanPortCircuit.expr (F G root)).compile

noncomputable def grid (k:ℕ) : Circuit ℤ (Mark G root⊕Arc N) Unit :=
  .seq (wire G root) (GridCNFCircuit.circuit (F G root) k (coefficient k))

theorem front (X:Arc N→ℤ) (z:Mark G root→ℤ) :
    (wire G root).run (Sum.elim z X)=inputs (F G root) (HamiltonianPorts.weights G root X) z := by
  rw [←run_id]
  exact WeightedPortWiring.value (RingHom.id ℤ) _ _ _

theorem weight_fit (X:Arc N→ℤ) (h:ℕ) (fit:∀e,|X e|≤(2:ℤ)^h) (v:HamiltonianPorts.Variables G root) (b:Bool) :
    |HamiltonianPorts.weights G root X v b|≤(2:ℤ)^h := by
  have unit:1≤(2:ℤ)^h:=one_le_pow₀ (by norm_num)
  unfold HamiltonianPorts.weights WeightedInjection.weights
  split_ifs <;> first | exact fit _ | simpa using unit

theorem boolean_run (X:Arc N→ℤ) (z:Mark G root→ℤ) :
    (boolean G root).run (Sum.elim z X) ()=MvPolynomial.eval z (HamiltonianPorts.markerPolynomial G root X) := by
  change (BooleanPortCircuit.expr (F G root)).compile.run ((wire G root).run _) ()=_
  rw [front,evaluates,BooleanPortCircuit.correct];rfl

theorem grid_run (k:ℕ) (hk:2≤k) (X:Arc N→ℤ) (z:Mark G root→ℤ) :
    (grid G root k).run (Sum.elim z X) ()=MvPolynomial.eval z (GridHamiltonian.polynomial G root (node k) X) := by
  change (GridCNFCircuit.circuit (F G root) k (coefficient k)).run ((wire G root).run _) ()=_
  rw [front]
  exact evaluated_grid _ _ k (by omega) z

theorem boolean_words (X:Arc N→ℤ) (h:ℕ) (fit:∀e,|X e|≤(2:ℤ)^h) (y:Mark G root→Bool) :
    let W:=boolBits (F G root) h+2
    let p:=compile W (boolean G root)
    let z:=bpoint (F G root) y
    p.gates≤2+boolPrice (F G root)*gateBudget W ∧
      (bitWord (fun j=>p.run (words W (Sum.elim z X)) ((),j))).toInt=
        MvPolynomial.eval z (HamiltonianPorts.markerPolynomial G root X) := by
  let F:=F G root
  let z:=bpoint F y
  let U:=HamiltonianPorts.weights G root X
  let W:=boolBits F h+2
  have ar:=HamiltonianPorts.local_arity G root
  have pc:(boolean G root).gates≤boolPrice F:=by
    rw [boolean,Circuit.gates,wire,WeightedPortWiring.cost,zero_add]
    exact BooleanPortCircuit.cost F ar.1 ar.2
  have val:=at_output _ (boolean_height F U ar.1 ar.2 h (weight_fit G root X h fit) y)
  have hb:|(boolean G root).run (Sum.elim z X) ()|≤(2:ℤ)^boolBits F h:=by
    change |(BooleanPortCircuit.expr F).compile.run ((wire G root).run _) ()|≤_
    rw [front,Expr.compile_value];exact val
  exact ⟨(IntegerCircuit.cost _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ pc) 2),
    (IntegerCircuit.signed _ _ () _ hb).trans (boolean_run G root X z)⟩

theorem grid_words (k h:ℕ) (hk:2≤k) (X:Arc N→ℤ) (fit:∀e,|X e|≤(2:ℤ)^h) (y:Mark G root→Fin k) :
    let W:=gridBits (F G root) k h+2
    let p:=compile W (grid G root k)
    let z:=fun e=>node k (y e)
    p.gates≤2+(2*Fintype.card (Mark G root)*(k-2).size+gridPrice (F G root))*gateBudget W ∧
      (bitWord (fun j=>p.run (words W (Sum.elim z X)) ((),j))).toInt=
        MvPolynomial.eval z (GridHamiltonian.polynomial G root (node k) X) := by
  let F:=F G root
  let z:Mark G root→ℤ:=fun e=>node k (y e)
  let U:=HamiltonianPorts.weights G root X
  have ar:=HamiltonianPorts.local_arity G root
  have pc:(grid G root k).gates≤2*Fintype.card (Mark G root)*(k-2).size+gridPrice F:=by
    rw [grid,Circuit.gates,wire,WeightedPortWiring.cost,zero_add]
    simpa only [gridPrice,Nat.add_assoc] using GridCNFCircuit.cost F ar.1 ar.2 k (coefficient k)
  have hb:|(grid G root k).run (Sum.elim z X) ()|≤(2:ℤ)^gridBits F k h:=by
    change |(GridCNFCircuit.circuit F k (coefficient k)).run ((wire G root).run _) ()|≤_
    rw [front];exact grid_size F U ar.1 ar.2 k h (weight_fit G root X h fit) y
  exact ⟨(IntegerCircuit.cost _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ pc) 2),
    (IntegerCircuit.signed _ _ () _ hb).trans (grid_run G root k hk X z)⟩

#print axioms boolean_words
#print axioms grid_words

end Paper7.HamiltonianValues
