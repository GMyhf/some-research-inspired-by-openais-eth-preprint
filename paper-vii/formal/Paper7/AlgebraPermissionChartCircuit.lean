import Paper7.FinitePrecisionChart
import Paper7.FinitePrecisionIntegerCircuit

/-! The actual recursive Fermat chart and its inverse retain the previous
argument as a wire. Their shared circuit costs grow linearly in the
block length and in the requested output precision. -/

namespace Paper7.PermissionChartCircuit

open TreeDescent FinitePrecision NativeComplexity

abbrev Code (I : Type) := Circuit ℤ I Unit

def read {I : Type} (i : I) : Code I := .wiring (fun _ => .inl i)
def lit {I : Type} (z : ℤ) : Code I := .wiring (fun _ => .inr z)
def join {I : Type} (o : Op) (a b : Code I) : Code I :=
  .seq (.par a b) (.gate o (.inl (.inl ())) (.inl (.inr ())))

@[simp] theorem read_run {I : Type} (i : I) (x : I → ℤ) : (read i).run x () = x i := rfl
@[simp] theorem lit_run {I : Type} (z : ℤ) (x : I → ℤ) : (lit z).run x () = z := rfl
@[simp] theorem join_run {I : Type} (o : Op) (a b : Code I) (x : I → ℤ) :
    (join o a b).run x () = o.eval (a.run x ()) (b.run x ()) := rfl

@[simp] theorem read_cost {I : Type} (i : I) : (read i).gates = 0 := rfl
@[simp] theorem lit_cost {I : Type} (z : ℤ) : (lit (I := I) z).gates = 0 := rfl
@[simp] theorem join_cost {I : Type} (o : Op) (a b : Code I) :
    (join o a b).gates = a.gates + b.gates + 1 := rfl

def correction (r : ℤ) (s : ℕ) : Code Unit :=
  join .mul (read ()) (join .add (lit (-r)) (join .mul (lit (-(2^s))) (read ())))

theorem correction_run (r z : ℤ) (s : ℕ) :
    (correction r s).run (fun _ => z) () = -r*z-2^s*z^2 := by
  simp [correction,Op.eval]; ring

def first : Code (Unit ⊕ Unit) := read (.inl ())
def second : Code (Unit ⊕ Unit) := read (.inr ())

def tail (r : ℤ) : ℕ → Code Unit
  | 0 => lit 0
  | s+1 =>
    let nextArg := join .add first (join .mul (lit 2) second)
    .seq (.par (read ()) (correction r s))
      (join .add second (.seq nextArg (tail (delta r) s)))

theorem tail_cost (r : ℤ) (s : ℕ) : (tail r s).gates = 6*s := by
  induction s generalizing r with
  | zero => rfl
  | succ s ih =>
    simp only [tail,Circuit.gates,first,second,correction,join_cost,lit_cost,read_cost,ih]
    omega

theorem tail_run (r z : ℤ) (s : ℕ) : (tail r s).run (fun _ => z) () = (chartTail r s).eval z := by
  induction s generalizing r z with
  | zero => simp [tail,chartTail]
  | succ s ih =>
    let c := -r*z-2^s*z^2
    have nextArg : (join .add first (join .mul (lit 2) second)).run
        ((Circuit.par (read ()) (correction r s)).run (fun _ => z)) = fun _ => z+2*c := by
      funext i; cases i
      simp [first,second,Circuit.run,correction_run,Op.eval,c]
    change (correction r s).run (fun _ => z) () + (tail (delta r) s).run _ () = _
    rw [nextArg,ih,correction_run]
    change _ = ((-Polynomial.C r * Polynomial.X - (2 : Polynomial ℤ)^s * Polynomial.X^2) +
      (chartTail (delta r) s).comp (Polynomial.X + 2 * (-Polynomial.C r * Polynomial.X -
        (2 : Polynomial ℤ)^s * Polynomial.X^2))).eval z
    simp [c]

def inverse (r : ℤ) (s : ℕ) : ℕ → Code Unit
  | 0 => lit 0
  | p+1 => .seq (.par (read ()) (inverse r s p))
    (join .add (join .add first (lit (-(deltaIter r s))))
      (join .mul (lit (-2)) (.seq second (tail r s))))

theorem inverse_cost (r : ℤ) (s p : ℕ) : (inverse r s p).gates = p * (6*s+3) := by
  induction p with
  | zero => simp [inverse]
  | succ p ih =>
    simp only [inverse,Circuit.gates,first,second,join_cost,lit_cost,read_cost,ih,tail_cost]
    ring

theorem inverse_run (r y : ℤ) (s p : ℕ) :
    (inverse r s p).run (fun _ => y) () = (inverseChart r s p).eval y := by
  induction p with
  | zero => simp [inverse,inverseChart]
  | succ p ih =>
    change (y + -(deltaIter r s)) + (-2)*(tail r s).run (fun _ => (inverse r s p).run (fun _=>y) ()) () = _
    rw [ih,tail_run]
    simp [inverseChart,sub_eq_add_neg]

theorem binary (r : ℤ) (s p B : ℕ) :
    (IntegerCircuit.compile B (inverse r s p)).gates ≤
      2 + p*(6*s+3)*BinaryPanel.gateBudget B ∧ ∀ y : ℤ,
    (IntegerCircuit.compile B (inverse r s p)).run (IntegerCircuit.words B (fun _ => y)) =
      IntegerCircuit.words B (fun _ => (inverseChart r s p).eval y) := by
  refine ⟨(IntegerCircuit.cost _).trans_eq (by rw [inverse_cost]),?_⟩
  intro y
  rw [IntegerCircuit.run]
  exact congrArg (IntegerCircuit.words B) (funext (fun _ => inverse_run r y s p))

#print axioms tail_cost
#print axioms tail_run
#print axioms inverse_cost
#print axioms inverse_run
#print axioms binary

end Paper7.PermissionChartCircuit
