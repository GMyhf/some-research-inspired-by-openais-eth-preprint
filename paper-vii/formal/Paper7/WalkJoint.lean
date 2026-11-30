import Paper7.WalkHamiltonian
import Paper7.HamiltonianMultilinear

set_option maxHeartbeats 1200000

namespace Paper7.WalkJoint

open MvPolynomial RootedWalk
open scoped BigOperators Classical

variable {n : ℕ} {R : Type} [CommRing R]

noncomputable local instance finDecidable (k : ℕ) : DecidableEq (Fin k) :=
  fun _ _ => Classical.propDecidable _

def cycles : Cycles (n:=n) ≃ HamiltonianPolynomial.Supported (fun _ _ : Fin (n+1) => true) where
  toFun f := ⟨⟨f.val,fun _ => rfl⟩,f.property⟩
  invFun f := ⟨f.val.val,f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem spanning_sum :
    (∑ f : Cycles (n:=n),∏ v,(X (v,f.val v) : MvPolynomial (Fin (n+1)×Fin (n+1)) R))=
      HamiltonianPolynomial.polynomial (fun _ _ : Fin (n+1) => true)
        (X : Fin (n+1)×Fin (n+1) → MvPolynomial (Fin (n+1)×Fin (n+1)) R) := by
  unfold HamiltonianPolynomial.polynomial
  apply Fintype.sum_equiv cycles
  intro f
  rfl

theorem coefficient (root : Fin (n+1)) :
    coeff (BoxTop.exponent 1) (BooleanJoint.joint
      (WalkHamiltonian.polynomial root (fun i j =>
        (X (i,j) : MvPolynomial (Fin (n+1)×Fin (n+1)) R))))=
      HamiltonianPolynomial.polynomial (fun _ _ : Fin (n+1) => true)
        (X : Fin (n+1)×Fin (n+1) → MvPolynomial (Fin (n+1)×Fin (n+1)) R) := by
  rw [BooleanJoint.joint_coefficient,WalkHamiltonian.full_marker,spanning_sum (R:=R)]
  exact @BooleanMultilinear.fixed (Fin (n+1)×Fin (n+1)) R _
    (fun a b => Classical.propDecidable (a=b)) _ _
    (HamiltonianMultilinear.degree (R:=R) (fun _ _ : Fin (n+1) => true))

variable {N : ℕ}

noncomputable def full (root : Fin N) (k : ℕ) : MvPolynomial (WalkCircuit.Input N) R :=
  WalkPaths.row (fun i j => X (.inl (i,j))*X (.inr j)) root k root

theorem row_degree (root : Fin N) (k : ℕ) (v : Fin N) :
    (WalkPaths.row (fun i j => (X (.inl (i,j)) : MvPolynomial (WalkCircuit.Input N) R)*X (Sum.inr j))
      root k v).totalDegree≤2*k := by
  induction k generalizing v with
  | zero => simp [WalkPaths.row]; split_ifs <;> simp
  | succ k ih =>
    rw [WalkPaths.row]
    apply totalDegree_finsetSum_le
    intro u _
    have ha : ((X (.inl (u,v)) : MvPolynomial (WalkCircuit.Input N) R)*X (Sum.inr v)).totalDegree≤2 := by
      rcases subsingleton_or_nontrivial R with hR | hR
      · letI := hR
        rw [Subsingleton.elim ((X (.inl (u,v)) : MvPolynomial (WalkCircuit.Input N) R)*X (Sum.inr v)) 0]
        simp
      · letI := hR
        exact (totalDegree_mul _ _).trans (by simp)
    exact (totalDegree_mul _ _).trans (by have hh := Nat.add_le_add (ih u) ha; omega)

theorem circuit (root : Fin N) (k : ℕ) :
    (WalkCircuit.closed (R:=R) N root k).evalMap C X ()=full root k ∧
    (WalkCircuit.closed (R:=R) N root k).gates=(2*k+1)*N^2 ∧
    (full (R:=R) root k).totalDegree≤2*k :=
  ⟨WalkCircuit.correct N C X root k,WalkCircuit.cost N root k,row_degree (R:=R) root k root⟩

#print axioms coefficient
#print axioms circuit

end Paper7.WalkJoint
