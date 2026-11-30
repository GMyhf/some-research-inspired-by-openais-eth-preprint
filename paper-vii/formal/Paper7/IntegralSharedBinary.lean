import Paper7.IntegralSharedCircuit
import Paper7.HomogeneousCompilation

/-! The free-leaf scalar model: the real original DAG is compiled once;
inputs and constants remain wires. Each weighted linear gate costs three
binary operations and each weighted product costs two. -/

namespace Paper7.IntegralShared

open SharedCircuit TreeDescent HomogeneousCompilation

variable {I : Type} {R S : Type*}

def Gate.ops {n : ℕ} : Gate I R n → ℕ
  | .input _ | .constant _ => 0
  | .linear _ _ _ _ | .product _ _ _ => 1

def ops : {n : ℕ} → Program (Gate I R) n → ℕ
  | _, .empty => 0
  | _, .push p g => ops p+g.ops

theorem ops_map (f : R → S) {n : ℕ} (p : Program (Gate I R) n) :
    ops (map f p) = ops p := by
  induction p with
  | empty => rfl
  | push p g ih => cases g <;> simp [map,ops,Gate.map,Gate.ops,ih]

abbrev Registers (I : Type) (n : ℕ) := I ⊕ Fin n

def Gate.expr {n : ℕ} : Gate I R n → Expr R (Registers I n)
  | .input i => .atom (.inl (.inl i))
  | .constant c => .atom (.inr c)
  | .linear c d i j => .binary .add
      (.binary .mul (.atom (.inr c)) (.atom (.inl (.inr i))))
      (.binary .mul (.atom (.inr d)) (.atom (.inl (.inr j))))
  | .product c i j => .binary .mul (.atom (.inr c))
      (.binary .mul (.atom (.inl (.inr i))) (.atom (.inl (.inr j))))

def append {n : ℕ} (g : Gate I R n) : Circuit R (Registers I n) (Registers I (n+1)) :=
  .seq (.par (.wiring (fun i => .inl i)) g.expr.compile)
    (.wiring (fun z => match z with
      | .inl i => .inl (.inl (.inl i))
      | .inr i => Fin.cases (.inl (.inr ())) (fun j => .inl (.inl (.inr j))) i))

def binary : {n : ℕ} → Program (Gate I R) n → Circuit R I (Registers I n)
  | _, .empty => .wiring (fun z => match z with
      | .inl i => .inl i
      | .inr i => i.elim0)
  | _, .push p g => .seq (binary p) (append g)

def output {n : ℕ} (p : Program (Gate I R) n) (i : Fin n) : Circuit R I Unit :=
  .seq (binary p) (.wiring (fun _ => .inl (.inr i)))

theorem append_gates {n : ℕ} (g : Gate I R n) : (append g).gates ≤ 3*g.ops := by
  cases g <;> simp [append,Circuit.gates,Gate.expr,Gate.ops,Expr.ops]

theorem binary_gates {n : ℕ} (p : Program (Gate I R) n) : (binary p).gates ≤ 3*ops p := by
  induction p with
  | empty => rfl
  | push p g ih =>
    have h := append_gates g
    change (binary p).gates+(append g).gates ≤ 3*(ops p+g.ops)
    omega

theorem output_gates {n : ℕ} (p : Program (Gate I R) n) (i : Fin n) :
    (output p i).gates ≤ 3*ops p := by
  simpa only [output,Circuit.gates,Nat.add_zero] using binary_gates p

variable [CommRing R] [CommRing S]

theorem gate_expr (f : R →+* S) {n : ℕ} (g : Gate I R n)
    (x : I → S) (old : Fin n → S) :
    g.expr.evalMap f (Sum.elim x old) = (g.map f).value x old := by
  cases g <;> rfl

theorem append_values (f : R →+* S) {n : ℕ} (g : Gate I R n)
    (x : I → S) (old : Fin n → S) :
    (append g).evalMap f (Sum.elim x old) =
      Sum.elim x (Fin.cases ((g.map f).value x old) old) := by
  funext z
  cases z with
  | inl i => rfl
  | inr i =>
    refine Fin.cases ?_ (fun _ => rfl) i
    exact (expr_compile f g.expr _).trans (gate_expr f g x old)

theorem binary_values (f : R →+* S) {n : ℕ} (p : Program (Gate I R) n)
    (x : I → S) :
    (binary p).evalMap f x = Sum.elim x (values (map f p) x) := by
  induction p with
  | empty =>
    funext z
    cases z with
    | inl => rfl
    | inr i => exact i.elim0
  | push p g ih =>
    change (append g).evalMap f ((binary p).evalMap f x) = _
    rw [ih]
    exact append_values f g x _

theorem output_values (f : R →+* S) {n : ℕ} (p : Program (Gate I R) n)
    (i : Fin n) (x : I → S) :
    (output p i).evalMap f x () = values (map f p) x i := by
  change (binary p).evalMap f x (.inr i) = _
  rw [binary_values]
  rfl

theorem polynomial_eval {n : ℕ} (p : Program (Gate I R) n) (i : Fin n) (x : I → R) :
    MvPolynomial.eval x (polynomial p i) = values p x i := by
  induction p with
  | empty => exact i.elim0
  | push p g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    simp only [polynomial,values] at ih
    cases g <;> simp [polynomial,map,values,Program.run,Gate.map,Gate.value,ih]

end Paper7.IntegralShared

#print axioms Paper7.IntegralShared.output_gates
#print axioms Paper7.IntegralShared.output_values
