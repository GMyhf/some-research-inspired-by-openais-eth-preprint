import Paper7.SharedCircuit

/-! Weighted binary instructions, with an actual shared-register compiler.
Scalar multiplication at either input of a linear gate and at a product is
charged by the explicit constant/multiply instructions below. -/

namespace Paper7.IntegralShared

open SharedCircuit

inductive Gate (I R : Type*) (n : ℕ) where
  | input (i : I)
  | constant (c : R)
  | linear (c d : R) (i j : Fin n)
  | product (c : R) (i j : Fin n)

variable {I R S : Type*}

def Gate.value [Ring R] (x : I → R) {n : ℕ}
    (g : Gate I R n) (old : Fin n → R) : R :=
  match g with
  | .input i => x i
  | .constant c => c
  | .linear c d i j => c*old i+d*old j
  | .product c i j => c*(old i*old j)

def Gate.map (f : R → S) {n : ℕ} : Gate I R n → Gate I S n
  | .input i => .input i
  | .constant c => .constant (f c)
  | .linear c d i j => .linear (f c) (f d) i j
  | .product c i j => .product (f c) i j

def map (f : R → S) : {n : ℕ} → Program (Gate I R) n → Program (Gate I S) n
  | _, .empty => .empty
  | _, .push p g => .push (map f p) (g.map f)

def values [Ring R] {n : ℕ} (p : Program (Gate I R) n) (x : I → R) : Fin n → R :=
  p.run (Gate.value x)

theorem naturality [Ring R] [Ring S] (f : R →+* S) {n : ℕ}
    (p : Program (Gate I R) n) (x : I → R) (i : Fin n) :
    values (map f p) (f ∘ x) i = f (values p x i) := by
  induction p with
  | empty => exact Fin.elim0 i
  | push p g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    cases g <;> simp [values,Program.run,Gate.value,map,Gate.map,
      show (map f p).run (Gate.value (f ∘ x)) = f ∘ p.run (Gate.value x) from funext ih]

def Compiled.linear {n : ℕ} (p : Compiled I R n) (c d : R) (i j : Fin n) :
    Compiled I R (n+1) where
  length := p.length+5
  body := .push (.push (.push (.push (.push p.body (.constant c))
    (.mul 0 (p.port i).succ)) (.constant d))
    (.mul 0 (p.port j).succ.succ.succ)) (.add 2 0)
  port := Fin.cases 0 (fun k => (p.port k).succ.succ.succ.succ.succ)

def Compiled.product {n : ℕ} (p : Compiled I R n) (c : R) (i j : Fin n) :
    Compiled I R (n+1) where
  length := p.length+3
  body := .push (.push (.push p.body (.mul (p.port i) (p.port j)))
    (.constant c)) (.mul 0 1)
  port := Fin.cases 0 (fun k => (p.port k).succ.succ.succ)

def compile : {n : ℕ} → Program (Gate I R) n → Compiled I R n
  | _, .empty => ⟨0,.empty,Fin.elim0⟩
  | _, .push p (.input i) => (compile p).pushOne (.input i)
  | _, .push p (.constant c) => (compile p).pushOne (.constant c)
  | _, .push p (.linear c d i j) => Compiled.linear (compile p) c d i j
  | _, .push p (.product c i j) => Compiled.product (compile p) c i j

theorem gate_count {n : ℕ} (p : Program (Gate I R) n) :
    (compile p).length ≤ 5*n := by
  induction p with
  | empty => simp [compile]
  | push p g ih =>
    cases g <;> simp only [compile,Compiled.pushOne,Compiled.linear,Compiled.product] <;> omega

theorem compiled_values [Ring R] {n : ℕ} (p : Program (Gate I R) n)
    (x : I → R) (i : Fin n) :
    (compile p).body.values x ((compile p).port i) = values p x i := by
  induction p with
  | empty => exact Fin.elim0 i
  | push p g ih =>
    cases g with
    | input j => exact Fin.cases rfl (fun k => ih k) i
    | constant c => exact Fin.cases rfl (fun k => ih k) i
    | linear c d j k =>
      refine Fin.cases ?_ (fun l => ih l) i
      change c*(compile p).body.values x ((compile p).port j)+
        d*(compile p).body.values x ((compile p).port k) = _
      rw [ih j,ih k]
      rfl
    | product c j k =>
      refine Fin.cases ?_ (fun l => ih l) i
      change c*((compile p).body.values x ((compile p).port j)*
        (compile p).body.values x ((compile p).port k)) = _
      rw [ih j,ih k]
      rfl

theorem compiled_mapped_values [Ring R] [Ring S] (f : R →+* S) {n : ℕ}
    (p : Program (Gate I R) n) (x : I → S) (i : Fin n) :
    ((compile p).body.mapConstants f).values x ((compile p).port i) =
      values (map f p) x i := by
  induction p with
  | empty => exact Fin.elim0 i
  | push p g ih =>
    cases g with
    | input j => exact Fin.cases rfl (fun k => ih k) i
    | constant c => exact Fin.cases rfl (fun k => ih k) i
    | linear c d j k =>
      refine Fin.cases ?_ (fun l => ih l) i
      change f c*((compile p).body.mapConstants f).values x ((compile p).port j)+
        f d*((compile p).body.mapConstants f).values x ((compile p).port k) = _
      rw [ih j,ih k]
      rfl
    | product c j k =>
      refine Fin.cases ?_ (fun l => ih l) i
      change f c*(((compile p).body.mapConstants f).values x ((compile p).port j)*
        ((compile p).body.mapConstants f).values x ((compile p).port k)) = _
      rw [ih j,ih k]
      rfl

noncomputable def polynomial [CommRing R] {n : ℕ} (p : Program (Gate I R) n)
    (i : Fin n) : MvPolynomial I R := values (map MvPolynomial.C p) MvPolynomial.X i

theorem polynomial_naturality [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (p : Program (Gate I R) n) (i : Fin n) :
    polynomial (map f p) i = MvPolynomial.map f (polynomial p i) := by
  induction p with
  | empty => exact Fin.elim0 i
  | push p g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    cases g <;> simp [polynomial,map,values,Program.run,Gate.map,Gate.value,
      show (map MvPolynomial.C (map f p)).run (Gate.value MvPolynomial.X) =
        fun j => MvPolynomial.map f (polynomial p j) from funext ih]

end Paper7.IntegralShared

#print axioms Paper7.IntegralShared.compiled_values
#print axioms Paper7.IntegralShared.gate_count
