import Paper7.FinitePrecisionFeatureAxes

/-! Verification of a proposed heterogeneous feature law on every pair
of ordinary input states. The prediction is an explicit scalar circuit,
and the finite audit records every comparison and primitive call. -/

namespace Paper7.FeaturePadding

open TreeDescent FiniteArithmetic
open scoped BigOperators

variable {R J K M X Y Z : Type} [CommSemiring R] [Fintype J] [Fintype K] [Fintype M]

inductive Law (R J K M : Type) where
  | affine (c : M→R) (a : M→J→R) (b : M→K→R)
  | bilinear (T : M→J→K→R)

def Law.value (q : Law R J K M) (x : J→R) (y : K→R) (m : M) : R :=
  match q with
  | .affine c a b => c m+(∑j,a m j*x j)+(∑k,b m k*y k)
  | .bilinear T => ∑j,∑k,T m j k*(x j*y k)

noncomputable def Law.expr (q : Law R J K M) (m : M) : Expr R (J⊕K) :=
  match q with
  | .affine c a b => .binary .add (.binary .add (.atom (.inr (c m)))
      (finiteSum (fun j=>.binary .mul (.atom (.inr (a m j))) (.atom (.inl (.inl j))))))
      (finiteSum (fun k=>.binary .mul (.atom (.inr (b m k))) (.atom (.inl (.inr k)))))
  | .bilinear T => finiteSum (fun j=>finiteSum (fun k=>.binary .mul (.atom (.inr (T m j k)))
      (.binary .mul (.atom (.inl (.inl j))) (.atom (.inl (.inr k))))))

noncomputable def Law.circuit (q : Law R J K M) : Circuit R (J⊕K) M := collect q.expr

theorem Law.predict (q : Law R J K M) (x : J→R) (y : K→R) (m : M) :
    evaluate q.circuit (Sum.elim x y) m=q.value x y m := by
  rw [circuit,collect_value];cases q <;> simp [expr,exprValue,operation,finiteSum_value,value]

def Law.ops (q : Law R J K M) : ℕ :=
  Fintype.card M * match q with
    | .affine _ _ _ => 2*Fintype.card J+2*Fintype.card K+2
    | .bilinear _ => 3*Fintype.card J*Fintype.card K+Fintype.card J

theorem Law.circuit_ops (q : Law R J K M) : q.circuit.gates=q.ops := by
  classical
  rw [circuit,collect_ops]
  cases q <;> simp [expr,Expr.ops,finiteSum_ops,ops] <;> left <;> ring

omit [CommSemiring R] in
theorem Law.ops_bound (q : Law R J K M) (d : ℕ) (hj : Fintype.card J≤d)
    (hk : Fintype.card K≤d) (hm : Fintype.card M≤d) : q.ops≤6*(d+1)^3 := by
  have hprod := Nat.mul_le_mul hj hk
  cases q with
  | affine c a b =>
    change Fintype.card M*(2*Fintype.card J+2*Fintype.card K+2)≤_
    calc
      _≤d*(2*d+2*d+2) := Nat.mul_le_mul hm (by omega)
      _≤_ := by nlinarith
  | bilinear T =>
    change Fintype.card M*(3*Fintype.card J*Fintype.card K+Fintype.card J)≤_
    calc
      _≤d*(3*(d*d)+d) := Nat.mul_le_mul hm (by nlinarith)
      _≤_ := by nlinarith

structure AuditRow (R M : Type) where
  predicted : M→R
  observed : M→R
  ops : ℕ

noncomputable def inspect (q : Law R J K M) (h : X→Y→Z) (a : X→J→R) (b : Y→K→R) (c : Z→M→R)
    (s : X×Y) : AuditRow R M :=
  let lhs := a s.1
  let rhs := b s.2
  let output := h s.1 s.2
  ⟨evaluate q.circuit (Sum.elim lhs rhs), c output, q.circuit.gates⟩

variable [Fintype X] [Fintype Y]

noncomputable def audit (q : Law R J K M) (h : X→Y→Z) (a : X→J→R) (b : Y→K→R) (c : Z→M→R) :
    List (AuditRow R M) := (Finset.univ : Finset (X×Y)).toList.map (inspect q h a b c)

noncomputable def AuditRow.check [DecidableEq R] (r : AuditRow R M) : Bool :=
  decide (∀m,r.predicted m=r.observed m)

theorem audit_iff [DecidableEq R] (q : Law R J K M) (h : X→Y→Z) (a : X→J→R) (b : Y→K→R) (c : Z→M→R) :
    (audit q h a b c).all AuditRow.check=true ↔ ∀x y m,q.value (a x) (b y) m=c (h x y) m := by
  simp [audit,List.all_map,Function.comp_def,AuditRow.check,inspect,Law.predict,Prod.forall]

theorem audit_counts (q : Law R J K M) (h : X→Y→Z) (a : X→J→R) (b : Y→K→R) (c : Z→M→R) :
    let rows := audit q h a b c
    rows.length=Fintype.card X*Fintype.card Y ∧
      (rows.map AuditRow.ops).sum=Fintype.card X*Fintype.card Y*q.ops ∧
      (rows.map (fun _=>Fintype.card M)).sum=Fintype.card X*Fintype.card Y*Fintype.card M := by
  simp [audit,inspect,List.map_map,Function.comp_def,Law.circuit_ops]

#print axioms Law.circuit_ops
#print axioms Law.ops_bound
#print axioms audit_iff
#print axioms audit_counts

end Paper7.FeaturePadding
