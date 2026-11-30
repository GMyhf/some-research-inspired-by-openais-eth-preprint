import Paper7.WalkPaths

/-! A single shared matrix is reused in every row update. All scalar
multiplications and additions are charged; a matrix power is not a gate. -/

namespace Paper7.WalkCircuit

open TreeDescent HomogeneousCompilation CircuitBundles
open scoped BigOperators Classical

variable {R S : Type*} [CommRing R] [CommRing S] (N : ℕ)

abbrev Input := (Fin N×Fin N) ⊕ Fin N

def matrix : Circuit R (Input N) (Fin N×Fin N) :=
  bundle N (fun i => .bundle (fun j => .gate .mul (.inl (.inl (i,j))) (.inl (.inr j))))

def initial (root : Fin N) : Circuit R (Input N) (Input N) :=
  .par (matrix N) (.wiring (fun j => .inr (if j=root then 1 else 0)))

def dot (j : Fin N) : Expr R (Input N) :=
  sumExpr N (fun i => .binary .mul (.atom (.inl (.inr i))) (.atom (.inl (.inl (i,j)))))

def step : Circuit R (Input N) (Input N) :=
  .par (.wiring (fun ij => .inl (.inl ij))) (.bundle (fun j => (dot N j).compile))

def iterate : ℕ → Circuit R (Input N) (Input N)
  | 0 => .wiring (fun i => .inl i)
  | k+1 => .seq (iterate k) (step N)

def closed (root : Fin N) (k : ℕ) : Circuit R (Input N) Unit :=
  .seq (initial N root) (.seq (iterate N k) (.wiring (fun _ => .inl (.inr root))))

omit [CommRing R] in
theorem matrix_cost : (matrix (R:=R) N).gates=N^2 := by
  simp [matrix,CircuitBundles.cost,Circuit.gates,pow_two]

theorem step_cost : (step (R:=R) N).gates=2*N^2 := by
  simp [step,Circuit.gates,dot,sumExpr_ops,Expr.ops,pow_two]
  ring

theorem iterate_cost (k : ℕ) : (iterate (R:=R) N k).gates=2*k*N^2 := by
  induction k with
  | zero => simp [iterate,Circuit.gates]
  | succ k ih => simp only [iterate,Circuit.gates,ih,step_cost]; ring

theorem cost (root : Fin N) (k : ℕ) : (closed (R:=R) N root k).gates=(2*k+1)*N^2 := by
  simp only [closed,initial,Circuit.gates,matrix_cost,iterate_cost]
  ring

theorem matrix_value (f : R →+* S) (x : Input N → S) (i j : Fin N) :
    (matrix N).evalMap f x (i,j)=x (.inl (i,j))*x (.inr j) := by
  rw [matrix,CircuitBundles.value]
  rfl

theorem step_value (f : R →+* S) (x : Input N → S) :
    (step N).evalMap f x=Sum.elim (fun ij => x (.inl ij))
      (fun j => ∑ i, x (.inr i)*x (.inl (i,j))) := by
  funext a
  cases a with
  | inl ij => rfl
  | inr j =>
    change (dot N j).compile.evalMap f x ()=_
    rw [expr_compile]
    exact sumExpr_evalMap f N _ x

theorem iterate_value (f : R →+* S) (A : Fin N → Fin N → S) (root : Fin N) (k : ℕ) :
    (iterate N k).evalMap f (Sum.elim (fun ij => A ij.1 ij.2)
      (fun j => if j=root then 1 else 0))=
      Sum.elim (fun ij => A ij.1 ij.2) (WalkPaths.row A root k) := by
  induction k with
  | zero =>
    funext a
    cases a <;> simp [iterate,Circuit.evalMap,Wire.evalMap,WalkPaths.row]
  | succ k ih =>
    change (step N).evalMap f ((iterate N k).evalMap f _)=_
    rw [ih,step_value]
    rfl

theorem correct (f : R →+* S) (x : Input N → S) (root : Fin N) (k : ℕ) :
    (closed N root k).evalMap f x ()=
      WalkPaths.row (fun i j => x (.inl (i,j))*x (.inr j)) root k root := by
  have hi : (initial N root).evalMap f x=Sum.elim
      (fun ij => x (.inl ij)*x (.inr ij.2)) (fun j => if j=root then 1 else 0) := by
    funext a
    cases a with
    | inl ij => exact matrix_value N f x ij.1 ij.2
    | inr j => change f (if j=root then 1 else 0)=_; split_ifs <;> simp_all
  change (iterate N k).evalMap f ((initial N root).evalMap f x) (.inr root)=_
  rw [hi]
  exact congrFun (iterate_value N f (fun i j => x (.inl (i,j))*x (.inr j)) root k) (.inr root)

#print axioms cost
#print axioms correct

end Paper7.WalkCircuit
