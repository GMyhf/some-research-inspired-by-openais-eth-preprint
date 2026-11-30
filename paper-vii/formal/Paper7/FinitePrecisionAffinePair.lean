import Paper7.FinitePrecisionPrimitivePair
import Paper7.CircuitInlining

/-! Simultaneous extraction and translation of two homogeneous components
from one actual shared program. The auxiliary homogenizing input is wired
to one only after the coefficient compiler runs. -/

namespace Paper7.RadixGrid

open SharedCircuit ArithmeticCompilation HomogeneousCompilation TreeDescent MvPolynomial
open scoped BigOperators

variable {I : Type} {R S : Type*}

abbrev Extra (I : Type) := I ⊕ Unit

def parameterInput {n : ℕ} (p : Shifted (Extra I) R n) (i : I) (a : R) :
    Shifted (Extra I) R (n+1) where
  length := p.length+5
  body := .push (.push (.push (.push (.push p.body (.input (.inl i)))
    (.input (.inr ()))) (.constant a)) (.mul 0 1)) (.add 3 0)
  port := Fin.cases 0 (fun j => (p.port j).succ.succ.succ.succ.succ)

def parameterGate {n m : ℕ} (f : Fin n → Fin m) : ArithGate I R n → ArithGate (Extra I) R m
  | .input i => .input (.inl i)
  | .constant a => .constant a
  | .add i j => .add (f i) (f j)
  | .sub i j => .sub (f i) (f j)
  | .mul i j => .mul (f i) (f j)
  | .oneMinus i => .oneMinus (f i)

def parameterize (a : I → R) : {n : ℕ} → Program (ArithGate I R) n → Shifted (Extra I) R n
  | _, .empty => ⟨0,.empty,Fin.elim0⟩
  | _, .push p (.input i) => parameterInput (parameterize a p) i (a i)
  | _, .push p g => (parameterize a p).push (parameterGate (parameterize a p).port g)

theorem parameterize_cost (a : I → R) {n : ℕ} (p : Program (ArithGate I R) n) :
    (parameterize a p).length ≤ 5*n := by
  induction p with
  | empty => simp [parameterize]
  | push p g ih => cases g <;> simp only [parameterize,Shifted.push,parameterInput] <;> omega

theorem parameterize_values [CommRing R] [CommRing S] (f : R →+* S) (a : I → R)
    {n : ℕ} (p : Program (ArithGate I R) n) (x : I → S) (w : S) (i : Fin n) :
    ((parameterize a p).body.mapConstants f).values (Sum.elim x (fun _ => w)) ((parameterize a p).port i) =
      (p.mapConstants f).values (fun j => x j+f (a j)*w) i := by
  induction p with
  | empty => exact i.elim0
  | push p g ih =>
    cases g with
    | input j => exact Fin.cases rfl (fun k => ih k) i
    | constant c => exact Fin.cases rfl (fun k => ih k) i
    | add j k => exact Fin.cases (congrArg₂ (·+·) (ih j) (ih k)) (fun k => ih k) i
    | sub j k => exact Fin.cases (congrArg₂ (·-·) (ih j) (ih k)) (fun k => ih k) i
    | mul j k => exact Fin.cases (congrArg₂ (·*·) (ih j) (ih k)) (fun k => ih k) i
    | oneMinus j => exact Fin.cases (congrArg (1-·) (ih j)) (fun k => ih k) i

variable [CommRing R]

def translatedCoefficients (a : I → R) {n : ℕ} (p : Program (ArithGate I R) n) (D : ℕ) :
    Circuit R I (Fin n × Fin (D+1)) :=
  let u := parameterize a p
  .seq (.wiring fun j => match j with | .inl i => .inl i | .inr _ => .inr 1)
    (.seq (compileCoefficients D u.body) (.wiring fun z => .inl (.inr (u.port z.1,z.2))))

theorem translatedCoefficients_cost (a : I → R) {n : ℕ} (p : Program (ArithGate I R) n) (D : ℕ) :
    (translatedCoefficients a p D).gates ≤ 10*n*(D+1)^2 := by
  simp only [translatedCoefficients,Circuit.gates,zero_add,add_zero]
  have hh := compileCoefficients_cost D (parameterize a p).body
  exact hh.trans (Nat.mul_le_mul_right _ (by have := parameterize_cost a p;omega))

theorem translatedCoefficients_correct (a : I → R) {n : ℕ} (p : Program (ArithGate I R) n)
    (D : ℕ) (i : Fin n) (k : Fin (D+1)) :
    (translatedCoefficients a p D).evalMap C X (i,k) =
      DegreeComponent.translate a (homogeneousComponent k.val (p.formal.values X i)) := by
  classical
  let x : Extra I→MvPolynomial I R := Sum.elim X (fun _ => 1)
  have hx : (fun j : Extra I => Polynomial.C (x j)*Polynomial.X) =
      Sum.elim (fun j => Polynomial.C (X j)*Polynomial.X) (fun _ => Polynomial.X) := by
    funext z;rcases z with j|j <;> simp [x]
  have hsc : (Polynomial.mapRingHom (DegreeComponent.translate a)).comp DegreeComponent.scale =
      eval₂Hom (Polynomial.C.comp (C : R →+* MvPolynomial I R)) (fun j =>
        Polynomial.C (X j)*Polynomial.X+Polynomial.C (C (a j))*Polynomial.X) := by
    apply MvPolynomial.ringHom_ext
    · intro r;simp [DegreeComponent.scale,DegreeComponent.translate]
    · intro j;simp [DegreeComponent.scale,DegreeComponent.translate,add_mul]
  let init : Circuit R I (Extra I) := .wiring fun j => match j with
    | .inl t => .inl t | .inr _ => .inr 1
  have hi : init.evalMap C X = x := by
    funext z;cases z <;> simp [init,x,Circuit.evalMap,Wire.evalMap]
  change (compileCoefficients D (parameterize a p).body).evalMap C (init.evalMap C X)
    (.inr ((parameterize a p).port i,k)) = _
  rw [hi,compileCoefficients_correct]
  change (((parameterize a p).body.mapConstants (Polynomial.C.comp C)).values
    (fun j => Polynomial.C (x j)*Polynomial.X) ((parameterize a p).port i)).coeff k.val = _
  rw [hx,parameterize_values,← formal_eval₂]
  simp only [RingHom.comp_apply]
  rw [← hsc]
  simp [Polynomial.coeff_map,DegreeComponent.scale_coefficient]

private def argument {n : ℕ} (i : Fin n) : Expr R (I ⊕ Fin n) := .atom (.inl (.inr i))

private def macroGate {n : ℕ} (g : ArithGate I R n) : CircuitInlining.Macro I R n :=
  let e : Expr R (I ⊕ Fin n) := match g with
    | .input i => .atom (.inl (.inl i))
    | .constant c => .atom (.inr c)
    | .add i j => .binary .add (argument i) (argument j)
    | .sub i j => .binary .add (argument i) (.binary .mul (.atom (.inr (-1))) (argument j))
    | .mul i j => .binary .mul (argument i) (argument j)
    | .oneMinus i => .binary .add (.atom (.inr 1)) (.binary .mul (.atom (.inr (-1))) (argument i))
  e.compile

private def macroBody : {n : ℕ} → Program (ArithGate I R) n → Program (CircuitInlining.Macro I R) n
  | _, .empty => .empty
  | _, .push p g => .push (macroBody p) (macroGate g)

private theorem macro_budget {n : ℕ} (p : Program (ArithGate I R) n) :
    CircuitInlining.budget (macroBody p) ≤ 2*n := by
  induction p with
  | empty => rfl
  | push p g ih =>
    cases g <;> simp only [macroBody,CircuitInlining.budget,macroGate,Expr.compile_ops,
      Expr.ops,argument] <;> omega

private theorem macro_values [CommRing S] (f : R →+* S) {n : ℕ} (p : Program (ArithGate I R) n)
    (x : I → S) (i : Fin n) :
    (macroBody p).run (CircuitInlining.interpretation f x) i=(p.mapConstants f).values x i := by
  induction p with
  | empty => exact i.elim0
  | push p g ih =>
    refine Fin.cases ?_ (fun _ => ih _) i
    have hp := funext ih
    cases g <;> simp [macroBody,Program.run,Program.values,Program.mapConstants,
      CircuitInlining.interpretation,macroGate,expr_compile,argument,Expr.evalMap,
      Wire.evalMap,Op.eval,ArithGate.mapConstants,ArithGate.interpret,hp,sub_eq_add_neg]

def lowerProgram {n : ℕ} (p : Program (ArithGate I R) n) (i : Fin n) : Circuit R I Unit :=
  CircuitInlining.select (macroBody p) i

theorem lowerProgram_cost {n : ℕ} (p : Program (ArithGate I R) n) (i : Fin n) :
    (lowerProgram p i).gates≤2*n := (CircuitInlining.select_cost _ _).le.trans (macro_budget p)

theorem lowerProgram_values [CommRing S] (f : R →+* S) {n : ℕ} (p : Program (ArithGate I R) n)
    (x : I→S) (i : Fin n) : (lowerProgram p i).evalMap f x ()=(p.mapConstants f).values x i :=
  (CircuitInlining.select_values f _ _ _).trans (macro_values f p x i)

#print axioms translatedCoefficients_cost
#print axioms translatedCoefficients_correct
#print axioms lowerProgram_values

end Paper7.RadixGrid
