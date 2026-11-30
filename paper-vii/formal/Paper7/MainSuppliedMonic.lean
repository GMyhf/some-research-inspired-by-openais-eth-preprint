import Paper7.MainSuppliedAxes

/-! Shared unreduced polynomial convolution and linear monic reduction in the
power basis. Every coefficient of the product is computed once. -/
namespace Paper7.MainSupplied
open TreeDescent HomogeneousCompilation MainReconstruction Polynomial
open scoped BigOperators Polynomial

abbrev Long (n : ℕ) := Fin (2*n+1+1)

def extend (n : ℕ) (side : Fin (n+1)→Fin (n+1)⊕Fin (n+1)) (i : Long n) :
    Wire ℚ (Fin (n+1)⊕Fin (n+1)) :=
  if h : i.val<n+1 then .inl (side ⟨i.val,h⟩) else .inr 0

def convolution (n : ℕ) : Circuit ℚ (Fin (n+1)⊕Fin (n+1)) (Long n) :=
  .seq (.wiring (Sum.elim (extend n .inl) (extend n .inr))) (pair (2*n+1) .mul)

def reduceRows (n : ℕ) (c : Fin (n+1)→ℚ) : Circuit ℚ (Long n) (Fin (n+1)) :=
  .bundle fun k => (sumExpr (2*n+1+1) (fun i => (show Expr ℚ (Long n) from
    .binary .mul (.atom (.inl i)) (.atom (.inr (PermissionCompanion.power c i.val k)))))).compile

def monicNode (n : ℕ) (c : Fin (n+1)→ℚ) (op : Op) :
    Circuit ℚ (Fin (n+1)⊕Fin (n+1)) (Fin (n+1)) :=
  match op with
  | .add => pair n .add
  | .mul => .seq (convolution n) (reduceRows n c)

theorem monic_price (n : ℕ) (c : Fin (n+1)→ℚ) (op : Op) :
    (monicNode n c op).gates≤12*(n+1)^2 := by
  cases op with
  | add => exact (pair_bound n .add).trans (by omega)
  | mul =>
    have h := pair_bound (2*n+1) .mul
    simp only [monicNode,convolution,reduceRows,Circuit.gates,Expr.compile_ops,sumExpr_ops,Expr.ops,
      Nat.zero_add,Nat.add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one]
    nlinarith only [h]

theorem low_coeff {n : ℕ} (v : Fin (n+1)→ℚ) (i : ℕ) :
    (PermissionCompanion.poly v).coeff i = if h : i<n+1 then v ⟨i,h⟩ else 0 := by
  rw [PermissionCompanion.poly,finset_sum_coeff]
  simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases h : i<n+1
  · rw [dif_pos h,Finset.sum_eq_single (⟨i,h⟩ : Fin (n+1))]
    · simp
    · intro j _ hj
      exact if_neg (fun e => hj (Fin.ext e.symm))
    · simp
  · rw [dif_neg h]
    exact Finset.sum_eq_zero (fun j _ => if_neg (by have := j.isLt;omega))

theorem convolution_value {n : ℕ} (x y : Fin (n+1)→ℚ) (k : Long n) :
    (convolution n).evalMap (RingHom.id _) (Sum.elim x y) k=
      (PermissionCompanion.poly x*PermissionCompanion.poly y).coeff k.val := by
  let xx := PermissionCompanion.poly x
  let yy := PermissionCompanion.poly y
  have wires : (Circuit.wiring (Sum.elim (extend n .inl) (extend n .inr))).evalMap (RingHom.id _) (Sum.elim x y)=
      Sum.elim (fun i : Long n => xx.coeff i.val) (fun i : Long n => yy.coeff i.val) := by
    funext u
    cases u with
    | inl i => simp only [Circuit.evalMap,Sum.elim_inl,xx,low_coeff]; dsimp only [extend];split <;> rfl
    | inr i => simp only [Circuit.evalMap,Sum.elim_inr,yy,low_coeff]; dsimp only [extend];split <;> rfl
  change (pair (2*n+1) .mul).evalMap (RingHom.id _) _ k=_
  rw [wires]
  exact (expr_compile ..).trans (MainScalar.pair_eval (RingHom.id ℚ) _ .mul k xx yy)

variable (f : ℚ[X]) (hm : f.Monic) {n : ℕ} (deg : f.natDegree=n+1)

local notation "B" => PermissionCompanionPolynomial.basis f hm deg
local notation "C₀" => PermissionCompanionPolynomial.coeffs f (n:=n)
local notation "u₀" => AdjoinRoot.root f

theorem eval_coordinates (v : Fin (n+1)→ℚ) :
    aeval u₀ (PermissionCompanion.poly v)=∑i, v i • B i := by
  simp only [PermissionCompanion.poly,map_sum,map_mul,map_pow,aeval_C,aeval_X,Algebra.smul_def,
    PermissionCompanionPolynomial.powers]

theorem power_coordinates (i : ℕ) (j : Fin (n+1)) :
    (B).repr (u₀^i) j=PermissionCompanion.power C₀ i j := by
  rw [← PermissionCompanion.powers C₀ u₀ (PermissionCompanionPolynomial.relation f hm deg) i,
    eval_coordinates f hm deg]
  simp only [map_sum,map_smul,Module.Basis.repr_self,Finsupp.finset_sum_apply,Finsupp.smul_apply,
    Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem reduction_value (x y : AdjoinRoot f) (k : Fin (n+1)) :
    (monicNode n C₀ .mul).evalMap (RingHom.id ℚ) (Sum.elim (fun i => (B).repr x i) (fun i => (B).repr y i)) k=
      (B).repr (x*y) k := by
  let xx := PermissionCompanion.poly (fun i => (B).repr x i)
  let yy := PermissionCompanion.poly (fun i => (B).repr y i)
  have le (v : Fin (n+1)→ℚ) : (PermissionCompanion.poly v).natDegree≤n :=
    natDegree_le_iff_coeff_eq_zero.mpr (fun j h => by rw [low_coeff,dif_neg (by omega)])
  have hdeg : (xx*yy).natDegree<2*n+1+1 := by
    have h := (natDegree_mul_le (p:=xx) (q:=yy)).trans (Nat.add_le_add (le _) (le _));omega
  have hrep (z : AdjoinRoot f) : aeval u₀ (PermissionCompanion.poly (fun i => (B).repr z i))=z := by
    rw [eval_coordinates f hm deg,(B).sum_repr]
  have product : x*y=∑ i : Long n,(xx*yy).coeff i.val • (u₀^i.val) := by
    calc
      _ = aeval u₀ (xx*yy) := by rw [map_mul,hrep,hrep]
      _ = _ := by
        conv_lhs => rw [(xx*yy).as_sum_range_C_mul_X_pow' hdeg]
        rw [Fin.sum_univ_eq_sum_range (fun i => (xx*yy).coeff i • u₀^i)]
        simp only [map_sum,map_mul,map_pow,aeval_C,aeval_X,Algebra.smul_def]
  change (sumExpr _ _).compile.evalMap (RingHom.id ℚ) ((convolution n).evalMap _ _) ()=_
  rw [product]
  simp only [expr_compile,sumExpr_evalMap,Expr.evalMap,Wire.evalMap,Op.eval,Sum.elim_inl,Sum.elim_inr,convolution_value,
    RingHom.id_apply,map_sum,map_smul,Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul,
    power_coordinates f hm deg]
  rfl

noncomputable def monicCompile {I O : Type} (P : Circuit (AdjoinRoot f) I O) :=
  translate (fun c k => (B).repr c k) (monicNode n C₀) P

theorem monic_gates {I O : Type} (P : Circuit (AdjoinRoot f) I O) :
    (monicCompile f hm deg P).gates≤12*(n+1)^2*P.gates := by
  rw [monicCompile,translate_charge]
  exact charge_bound _ _ (monic_price n _) P

theorem monic_correct {I O : Type} (P : Circuit (AdjoinRoot f) I O)
    (x : I→AdjoinRoot f) (o : O) (k : Fin (n+1)) :
    (monicCompile f hm deg P).evalMap (RingHom.id ℚ) (fun t => (B).repr (x t.1) t.2) (o,k) =
      (B).repr (P.evalMap (RingHom.id _) x o) k := by
  apply translate_correct (RingHom.id _) (RingHom.id ℚ) (fun z i => (B).repr z i) _ _ (fun _ _ => rfl)
  intro op a b j
  cases op with
  | add => simp [monicNode,pair,MainScalar.pairExpr,Circuit.evalMap,Expr.compile,Op.eval,Wire.evalMap,Finsupp.add_apply]
  | mul => exact reduction_value f hm deg a b j

end Paper7.MainSupplied
#print axioms Paper7.MainSupplied.monic_correct
#print axioms Paper7.MainSupplied.monic_gates
