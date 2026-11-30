import Paper7.CircuitBundles

/-! Shared scalar convolution for arbitrary polynomial input wires. The
grading can involve only marker variables and leave weight variables at
degree zero; no formal-degree bound on internal gates is required. -/

namespace Paper7.PolynomialCircuit

open TreeDescent HomogeneousCompilation
open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S] {I O : Type}

def wire {d : ℕ} (w : Wire R I) (k : Fin (d+1)) : Wire R (I×Fin (d+1)) :=
  match w with
  | .inl i => .inl (i,k)
  | .inr r => .inr (if k.val=0 then r else 0)

def coefficient {d : ℕ} (op : Op) (a b : Wire R I) (k : Fin (d+1)) : Expr R (I×Fin (d+1)) :=
  match op with
  | .add => .binary .add (.atom (wire a k)) (.atom (wire b k))
  | .mul => sumExpr (k.val+1) (fun j =>
      .binary .mul (.atom (wire a (convolutionLeft k j))) (.atom (wire b (convolutionRight k j))))

theorem coefficient_cost {d : ℕ} (op : Op) (a b : Wire R I) (k : Fin (d+1)) :
    (coefficient op a b k).ops≤2*(d+1) := by
  cases op <;> simp [coefficient,Expr.ops,sumExpr_ops] <;> omega

theorem wire_value (f : R →+* S) {d : ℕ} (w : Wire R I) (k : Fin (d+1)) (x : I → Polynomial S) :
    (wire w k).evalMap f (fun z => (x z.1).coeff z.2.val)=
      (w.evalMap (Polynomial.C.comp f) x).coeff k.val := by
  cases w with
  | inl i => rfl
  | inr r =>
    by_cases hk : k.val=0 <;> simp [wire,Wire.evalMap,Polynomial.coeff_C,hk]

theorem coefficient_value (f : R →+* S) {d : ℕ} (op : Op) (a b : Wire R I)
    (k : Fin (d+1)) (x : I → Polynomial S) :
    (coefficient op a b k).evalMap f (fun z => (x z.1).coeff z.2.val)=
      (op.eval (a.evalMap (Polynomial.C.comp f) x) (b.evalMap (Polynomial.C.comp f) x)).coeff k.val := by
  cases op with
  | add => simp [coefficient,Expr.evalMap,Op.eval,wire_value]
  | mul =>
    simp only [coefficient,sumExpr_evalMap,Expr.evalMap,Op.eval,wire_value,
      convolutionLeft,convolutionRight,Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l r =>
      (a.evalMap (Polynomial.C.comp f) x).coeff l*(b.evalMap (Polynomial.C.comp f) x).coeff r)]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      (a.evalMap (Polynomial.C.comp f) x).coeff j*
        (b.evalMap (Polynomial.C.comp f) x).coeff (k.val-j)) (k.val+1)

def compile (d : ℕ) : {I O : Type} → Circuit R I O → Circuit R (I×Fin (d+1)) (O×Fin (d+1))
  | _,_,.wiring w => .wiring (fun z => wire (w z.1) z.2)
  | _,_,.gate op a b => .seq (.bundle (fun k => (coefficient op a b k).compile))
      (.wiring (fun z => .inl z.2))
  | _,_,.seq p q => .seq (compile d p) (compile d q)
  | _,_,.par p q => .seq (.par (compile d p) (compile d q))
      (.wiring (fun z => .inl (z.1.elim (fun i => .inl (i,z.2)) (fun j => .inr (j,z.2)))))
  | _,_,.bundle cs => .seq (CircuitBundles.bundle _ (fun i => compile d (cs i)))
      (.wiring (fun z => .inl (z.1,((),z.2))))

theorem cost (d : ℕ) (c : Circuit R I O) : (compile d c).gates≤2*(d+1)^2*c.gates := by
  induction c with
  | wiring w => simp [compile,Circuit.gates]
  | gate op a b =>
    simp only [compile,Circuit.gates,Expr.compile_ops,add_zero,mul_one]
    calc
      _≤∑ _k : Fin (d+1),2*(d+1) := Finset.sum_le_sum (fun k _ => coefficient_cost op a b k)
      _=_ := by simp; ring
  | seq p q hp hq => simp only [compile,Circuit.gates]; nlinarith
  | par p q hp hq => simp only [compile,Circuit.gates,add_zero]; nlinarith
  | bundle cs ih =>
    simp only [compile,Circuit.gates,add_zero,CircuitBundles.cost]
    calc
      _≤∑ i,2*(d+1)^2*(cs i).gates := Finset.sum_le_sum (fun i _ => ih i)
      _=_ := (Finset.mul_sum ..).symm

theorem correct (f : R →+* S) (d : ℕ) (c : Circuit R I O) (x : I → Polynomial S)
    (o : O) (k : Fin (d+1)) :
    (compile d c).evalMap f (fun z => (x z.1).coeff z.2.val) (o,k)=
      (c.evalMap (Polynomial.C.comp f) x o).coeff k.val := by
  induction c generalizing k with
  | wiring w => exact wire_value f (w o) k x
  | gate op a b => exact (expr_compile f _ _).trans (coefficient_value f op a b k x)
  | seq p q hp hq =>
    change (compile d q).evalMap f ((compile d p).evalMap f _) (o,k)=_
    have he : (compile d p).evalMap f (fun z => (x z.1).coeff z.2.val)=
        (fun z => (p.evalMap (Polynomial.C.comp f) x z.1).coeff z.2.val) := by
      funext z; exact hp x z.1 z.2
    rw [he,hq]
    rfl
  | par p q hp hq =>
    cases o with
    | inl a => exact hp x a k
    | inr b => exact hq x b k
  | bundle cs ih =>
    change (CircuitBundles.bundle _ (fun i => compile d (cs i))).evalMap f _ (o,((),k))=_
    rw [CircuitBundles.value]
    exact ih o x () k

#print axioms coefficient_value
#print axioms cost
#print axioms correct

end Paper7.PolynomialCircuit
