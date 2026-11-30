import Paper7.MainSuppliedJets
import Paper7.AlgebraPermissionCompanionPolynomial

/-! Explicit scalar circuits for a public multiplication table in an arbitrary
finite free commutative algebra and for a true truncated polynomial quotient. -/
namespace Paper7.MainSupplied

open TreeDescent HomogeneousCompilation MainReconstruction Polynomial
open scoped BigOperators Polynomial

variable {S R : Type} [CommRing R] [CommRing S]

def denseNode (a : ℕ) (c : Fin a→Fin a→Fin a→R) (op : Op) :
    Circuit R (Fin a ⊕ Fin a) (Fin a) := .bundle fun k => (show Expr R (Fin a ⊕ Fin a) from match op with
  | .add => Expr.binary .add (.atom (.inl (.inl k))) (.atom (.inl (.inr k)))
  | .mul => sumExpr a (fun i => sumExpr a (fun j =>
    .binary .mul (.binary .mul (.atom (.inl (.inl i))) (.atom (.inl (.inr j)))) (.atom (.inr (c i j k)))))).compile

theorem dense_price (a : ℕ) (c : Fin a→Fin a→Fin a→R) (op : Op) (ha : 0<a) :
    (denseNode a c op).gates≤4*a^3 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  cases op <;> simp [denseNode,Circuit.gates,Expr.ops,sumExpr_ops] <;> ring_nf <;> omega

variable [Algebra R S]

noncomputable def constants {a : ℕ} (b : Module.Basis (Fin a) R S) (i j k : Fin a) := b.repr (b i*b j) k

theorem basis_product {a : ℕ} (b : Module.Basis (Fin a) R S) (x y : S) (k : Fin a) :
    b.repr (x*y) k = ∑ i,∑ j, (b.repr x i*b.repr y j)*constants b i j k := by
  calc
    _ = b.repr ((∑ i, b.repr x i • b i)*(∑ j, b.repr y j • b j)) k := by rw [b.sum_repr,b.sum_repr]
    _ = _ := by
      simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,
        Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [constants]
      ring

theorem dense_value {a : ℕ} (b : Module.Basis (Fin a) R S) (op : Op) (x y : S) (k : Fin a) :
    (denseNode a (constants b) op).evalMap (RingHom.id R)
      (Sum.elim (fun i => b.repr x i) (fun i => b.repr y i)) k = b.repr (op.eval x y) k := by
  cases op with
  | add => simp [denseNode,Circuit.evalMap,Expr.compile,Op.eval,Wire.evalMap,Finsupp.add_apply]
  | mul =>
    change (sumExpr a _).compile.evalMap _ _ ()=_
    simp only [expr_compile,sumExpr_evalMap,Expr.evalMap,Wire.evalMap,Op.eval,Sum.elim_inl,Sum.elim_inr,RingHom.id_apply]
    exact (basis_product b x y k).symm

noncomputable def denseCompile {I O : Type} {a : ℕ} (b : Module.Basis (Fin a) R S) (P : Circuit S I O) :=
  translate (fun c j => b.repr c j) (denseNode a (constants b)) P

theorem dense_correct {I O : Type} {a : ℕ} (b : Module.Basis (Fin a) R S) (P : Circuit S I O)
    (x : I→S) (o : O) (j : Fin a) :
    (denseCompile b P).evalMap (RingHom.id R) (fun t => b.repr (x t.1) t.2) (o,j) =
      b.repr (P.evalMap (RingHom.id S) x o) j :=
  translate_correct (RingHom.id S) (RingHom.id R) (fun c k => b.repr c k) _ _
    (fun _ _ => rfl) (dense_value b) P x o j

theorem dense_gates {I O : Type} {a : ℕ} (b : Module.Basis (Fin a) R S) (ha : 0<a) (P : Circuit S I O) :
    (denseCompile b P).gates≤4*a^3*P.gates := by
  rw [denseCompile,translate_charge]
  exact charge_bound _ _ (fun op => dense_price _ _ op ha) P

end Paper7.MainSupplied

#print axioms Paper7.MainSupplied.dense_correct
#print axioms Paper7.MainSupplied.dense_gates
