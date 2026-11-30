import Paper7.RegularQuotientCircuit

/-! Truncating a genuine arithmetic DAG on arbitrary power-series inputs.
The input coefficient tables are supplied explicitly, and all new register
coefficients are computed once and retained for shared uses. -/

namespace Paper7.SeriesCompilation

open scoped BigOperators
open SharedCircuit TreeDescent HomogeneousCompilation PowerSeries

variable {R S : Type*} {I : Type} [CommRing R] [CommRing S]

abbrev State (I : Type) (n d : ℕ) := (I × Fin (d+1)) ⊕ (Fin n × Fin (d+1))

def old {n d : ℕ} (i : Fin n) (k : Fin (d+1)) : Expr R (State I n d) :=
  .atom (.inl (.inr (i,k)))

def coefficient {n d : ℕ} (g : ArithGate I R n) (k : Fin (d+1)) : Expr R (State I n d) :=
  match g with
  | .input i => .atom (.inl (.inl (i,k)))
  | .constant c => .atom (.inr (if k.val=0 then c else 0))
  | .add i j => .binary .add (old i k) (old j k)
  | .sub i j => .binary .add (old i k) (.binary .mul (.atom (.inr (-1))) (old j k))
  | .mul i j => sumExpr (k.val+1) fun t =>
      .binary .mul (old i (convolutionLeft k t)) (old j (convolutionRight k t))
  | .oneMinus i => .binary .add (.atom (.inr (if k.val=0 then 1 else 0)))
      (.binary .mul (.atom (.inr (-1))) (old i k))

theorem coefficient_cost {n d : ℕ} (g : ArithGate I R n) (k : Fin (d+1)) :
    (coefficient g k).ops≤2*(d+1) := by
  cases g <;> simp [coefficient,old,sumExpr_ops,Expr.ops] <;> omega

noncomputable def values {n d : ℕ} (x : I → PowerSeries S)
    (a : Fin n → PowerSeries S) : State I n d → S :=
  Sum.elim (fun z => coeff z.2.val (x z.1)) (fun z => coeff z.2.val (a z.1))

theorem coefficient_correct (f : R →+* S) {n d : ℕ}
    (g : ArithGate I R n) (k : Fin (d+1)) (x : I → PowerSeries S)
    (a : Fin n → PowerSeries S) :
    (coefficient g k).evalMap f (values x a)=
      coeff k.val (ArithGate.interpret x (g.mapConstants (C.comp f)) a) := by
  cases g with
  | input i => rfl
  | constant c =>
      change f (if k.val=0 then c else 0)=coeff k.val (C (f c))
      rw [coeff_C]
      split_ifs <;> simp_all
  | add i j =>
      simp [coefficient,old,Expr.evalMap,Wire.evalMap,values,ArithGate.mapConstants,
        ArithGate.interpret,Op.eval]
  | sub i j =>
      simp [coefficient,old,Expr.evalMap,Wire.evalMap,values,ArithGate.mapConstants,
        ArithGate.interpret,Op.eval,sub_eq_add_neg]
  | mul i j =>
      simp only [coefficient,sumExpr_evalMap,Expr.evalMap,old,Wire.evalMap,values,
        Sum.elim_inl,Sum.elim_inr,Op.eval,ArithGate.mapConstants,ArithGate.interpret,
        convolutionLeft,convolutionRight,coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun l r => coeff l (a i)*coeff r (a j)) k.val]
      exact Fin.sum_univ_eq_sum_range (fun z => coeff z (a i)*coeff (k.val-z) (a j)) (k.val+1)
  | oneMinus i =>
      simp [coefficient,Expr.evalMap,Wire.evalMap,old,values,ArithGate.mapConstants,
        ArithGate.interpret,Op.eval,sub_eq_add_neg,apply_ite,coeff_one]

def append {n d : ℕ} (g : ArithGate I R n) : Circuit R (State I n d) (State I (n+1) d) :=
  .seq (.par (.wiring fun i => .inl i) (.bundle fun k => (coefficient g k).compile))
    (.wiring fun z => match z with
      | .inl i => .inl (.inl (.inl i))
      | .inr (i,k) => Fin.cases (.inl (.inr k))
          (fun j => .inl (.inl (.inr (j,k)))) i)

theorem append_cost {n d : ℕ} (g : ArithGate I R n) :
    (append (d:=d) g).gates≤2*(d+1)^2 := by
  simp only [append,Circuit.gates,Expr.compile_ops,zero_add,add_zero]
  calc
    _≤∑ _k : Fin (d+1), 2*(d+1) := Finset.sum_le_sum fun k _ => coefficient_cost g k
    _=_ := by simp; ring

theorem append_correct (f : R →+* S) {n d : ℕ} (g : ArithGate I R n)
    (x : I → PowerSeries S) (a : Fin n → PowerSeries S) :
    (append (d:=d) g).evalMap f (values x a)=
      values x (Fin.cases (ArithGate.interpret x (g.mapConstants (C.comp f)) a) a) := by
  funext z
  rcases z with i | ⟨i,k⟩
  · rfl
  · refine Fin.cases ?_ (fun _ => rfl) i
    exact (expr_compile f _ _).trans (coefficient_correct f g k x a)

def compile (d : ℕ) : {n : ℕ} → Program (ArithGate I R) n → Circuit R (I × Fin (d+1)) (State I n d)
  | _, .empty => .wiring fun z => match z with
      | .inl i => .inl i
      | .inr (i,_) => i.elim0
  | _, .push p g => .seq (compile d p) (append g)

theorem compile_cost (d : ℕ) {n : ℕ} (p : Program (ArithGate I R) n) :
    (compile d p).gates≤2*n*(d+1)^2 := by
  induction p with
  | empty => simp [compile,Circuit.gates]
  | @push n p g ih =>
      change (compile d p).gates+(append (d:=d) g).gates≤_
      have hh := append_cost (d:=d) g
      nlinarith

theorem compile_correct (f : R →+* S) (d : ℕ) {n : ℕ}
    (p : Program (ArithGate I R) n) (x : I → PowerSeries S) :
    (compile d p).evalMap f (fun z => coeff z.2.val (x z.1))=
      values x ((p.mapConstants (C.comp f)).values x) := by
  induction p with
  | empty =>
      funext z
      rcases z with i | ⟨i,_⟩
      · rfl
      · exact i.elim0
  | push p g ih =>
      change (append g).evalMap f ((compile d p).evalMap f _) = _
      rw [ih]
      exact append_correct f g x _

def extract (d : ℕ) {n : ℕ} (p : Program (ArithGate I R) n) (i : Fin n) :
    Circuit R (I × Fin (d+1)) Unit :=
  .seq (compile d p) (.wiring fun _ => .inl (.inr (i,⟨d,by omega⟩)))

theorem extract_cost (d : ℕ) {n : ℕ} (p : Program (ArithGate I R) n) (i : Fin n) :
    (extract d p i).gates≤2*n*(d+1)^2 := by
  simpa only [extract,Circuit.gates,add_zero] using compile_cost d p

theorem extract_correct (f : R →+* S) (d : ℕ) {n : ℕ}
    (p : Program (ArithGate I R) n) (i : Fin n) (x : I → PowerSeries S) :
    (extract d p i).evalMap f (fun z => coeff z.2.val (x z.1)) ()=
      coeff d ((p.mapConstants (C.comp f)).values x i) := by
  change (compile d p).evalMap f _ (.inr (i,⟨d,by omega⟩))=_
  rw [compile_correct]
  rfl

#print axioms coefficient_correct
#print axioms compile_cost
#print axioms compile_correct
#print axioms extract_cost
#print axioms extract_correct

end Paper7.SeriesCompilation
