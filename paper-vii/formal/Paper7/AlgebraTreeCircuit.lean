import Paper7.AlgebraTreeDescent
import Mathlib.Tactic.Linarith

/-! Ordinary scalar arithmetic DAGs. A wiring or a constant is free. A
binary arithmetic gate costs one. Sequential composition allows arbitrary
reuse of computed wires; parallel subgraphs are counted once each. -/

namespace Paper7.TreeDescent

open scoped BigOperators

inductive Op where | add | mul

def Op.eval {R : Type*} [CommRing R] (o : Op) (x y : R) :=
  match o with | .add => x+y | .mul => x*y

abbrev Wire (R I : Type*) := I ⊕ R

def Wire.eval {R I : Type*} (x : I → R) (w : Wire R I) : R := w.elim x id

inductive Circuit (R : Type u) : Type → Type → Type (max 1 u) where
  | wiring {I O : Type} (f : O → Wire R I) : Circuit R I O
  | gate {I : Type} (op : Op) (a b : Wire R I) : Circuit R I Unit
  | seq {I M O : Type} (before : Circuit R I M) (after : Circuit R M O) : Circuit R I O
  | par {I A B : Type} (left : Circuit R I A) (right : Circuit R I B) : Circuit R I (A ⊕ B)
  | bundle {I : Type} {m : ℕ} (parts : Fin m → Circuit R I Unit) : Circuit R I (Fin m)

def Circuit.run {R : Type*} [CommRing R] {I O : Type} (p : Circuit R I O) (x : I → R) : O → R :=
  match p with
  | .wiring f => fun i => (f i).eval x
  | .gate op a b => fun _ => op.eval (a.eval x) (b.eval x)
  | .seq p q => q.run (p.run x)
  | .par p q => Sum.elim (p.run x) (q.run x)
  | .bundle parts => fun i => (parts i).run x ()

def Circuit.gates {R : Type*} {I O : Type} (p : Circuit R I O) : ℕ :=
  match p with
  | .wiring _ => 0
  | .gate _ _ _ => 1
  | .seq p q | .par p q => p.gates + q.gates
  | .bundle parts => ∑ i, (parts i).gates

inductive Expr (R : Type u) (I : Type) where
  | atom (w : Wire R I)
  | binary (o : Op) (a b : Expr R I)

def Expr.value {R : Type*} [CommRing R] {I : Type} (x : I → R) : Expr R I → R
  | .atom w => w.eval x
  | .binary o a b => o.eval (a.value x) (b.value x)

def Expr.ops {R : Type*} {I : Type} : Expr R I → ℕ
  | .atom _ => 0
  | .binary _ a b => a.ops+b.ops+1

def Expr.compile {R : Type*} {I : Type} : Expr R I → Circuit R I Unit
  | .atom w => .wiring (fun _ => w)
  | .binary op a b => .seq (.par a.compile b.compile)
      (.gate op (.inl (.inl ())) (.inl (.inr ())))

@[simp] theorem Expr.compile_value {R : Type*} [CommRing R] {I : Type} (a : Expr R I) (x : I → R) :
    a.compile.run x () = a.value x := by
  induction a <;> simp_all [compile,value,Circuit.run,Wire.eval]

@[simp] theorem Expr.compile_ops {R : Type*} {I : Type} (a : Expr R I) : a.compile.gates = a.ops := by
  induction a <;> simp_all [compile,ops,Circuit.gates]

def sumExpr {R : Type*} [Zero R] {I : Type} : (n : ℕ) → (Fin n → Expr R I) → Expr R I
  | 0, _ => .atom (.inr 0)
  | n+1, f => .binary .add (f 0) (sumExpr n (fun i => f i.succ))

theorem sumExpr_value {R : Type*} [CommRing R] {I : Type} (n : ℕ) (f : Fin n → Expr R I) (x : I → R) :
    (sumExpr n f).value x = ∑ i, (f i).value x := by
  induction n with
  | zero => simp [sumExpr,Expr.value,Wire.eval]
  | succ n ih => simp [sumExpr,Expr.value,Op.eval,Fin.sum_univ_succ,ih]

theorem sumExpr_ops {R : Type*} [Zero R] {I : Type} (n : ℕ) (f : Fin n → Expr R I) :
    (sumExpr n f).ops = (∑ i, (f i).ops)+n := by
  induction n with
  | zero => simp [sumExpr,Expr.ops]
  | succ n ih => simp [sumExpr,Expr.ops,Fin.sum_univ_succ,ih]; omega

def Shape.Var : Shape → Type
  | .leaf a _ => Fin a
  | .join _ l r => l.Var ⊕ r.Var

def Shape.tableEntries : Shape → ℕ
  | .leaf a w => a*w
  | .join w l r => l.tableEntries+r.tableEntries+w*(l.width*r.width)

private def leafExpr {R : Type*} [CommRing R] {a w : ℕ} (d : Fin a → Fin w → R) (k : Fin w) :
    Expr R (Fin a) := sumExpr a
    (fun i => .binary .mul (.atom (.inl i)) (.atom (.inr (d i k))))

private def parentExpr {R : Type*} [CommRing R] {a b w : ℕ}
    (m : (Fin a × Fin b) → Fin w → R) (k : Fin w) : Expr R (Fin a ⊕ Fin b) :=
  sumExpr (a*b) (fun z =>
    let i := finProdFinEquiv.symm z
    .binary .mul (.binary .mul (.atom (.inl (.inl i.1))) (.atom (.inl (.inr i.2))))
      (.atom (.inr (m i k))))

/-- Each child is built once, with its output vector made available as
wire references to all coefficient multiplications at the parent. -/
def compileTree {R : Type*} [CommRing R] (t : Shape) : t.Tables R → Circuit R t.Var (Fin t.width) :=
  match t with
  | .leaf _ _ => fun d => .bundle (fun k => (leafExpr d k).compile)
  | .join _ l r => fun d =>
    let p := Circuit.seq (.wiring fun i => .inl (Sum.inl i)) (compileTree l d.1)
    let q := Circuit.seq (.wiring fun i => .inl (Sum.inr i)) (compileTree r d.2.1)
    .seq (.par p q) (.bundle fun k => (parentExpr d.2.2 k).compile)

theorem compileTree_gate_bound {R : Type*} [CommRing R] (t : Shape) (d : t.Tables R) :
    (compileTree t d).gates ≤ 3*t.tableEntries := by
  induction t with
  | leaf a w =>
    simp [compileTree,Circuit.gates,leafExpr,sumExpr_ops,Expr.ops,Shape.tableEntries,Shape.width]
    nlinarith
  | join w l r hl hr =>
    simp [compileTree,Circuit.gates,parentExpr,sumExpr_ops,Expr.ops,Shape.tableEntries,Shape.width]
    have hL := hl d.1
    have hR := hr d.2.1
    nlinarith

def polynomialState {R : Type*} [CommRing R] (t : Shape) :
    t.Tables R → (t.Var → R) → Fin t.width → R :=
  match t with
  | .leaf a _ => fun d x => ∑ i : Fin a, x i • d i
  | .join _ l r => fun d x => tensorValue d.2.2
      (polynomialState l d.1 (x ∘ Sum.inl)) (polynomialState r d.2.1 (x ∘ Sum.inr))

theorem compileTree_run {R : Type*} [CommRing R] (t : Shape) (d : t.Tables R) (x : t.Var → R) :
    (compileTree t d).run x = polynomialState t d x := by
  induction t with
  | leaf a w =>
    funext k
    simp [compileTree,Circuit.run,leafExpr,sumExpr_value,Expr.value,Wire.eval,Op.eval,
      polynomialState,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  | join w l r hl hr =>
    funext k
    change (parentExpr d.2.2 k).compile.run _ () = _
    rw [Expr.compile_value]
    let a := polynomialState l d.1 (x ∘ Sum.inl)
    let b := polynomialState r d.2.1 (x ∘ Sum.inr)
    have hp : ((compileTree l d.1).run (x ∘ Sum.inl)) = a := hl _ _
    have hq : ((compileTree r d.2.1).run (x ∘ Sum.inr)) = b := hr _ _
    change (parentExpr d.2.2 k).value (Sum.elim ((compileTree l d.1).run (x ∘ Sum.inl))
      ((compileTree r d.2.1).run (x ∘ Sum.inr))) = _
    rw [hp,hq]
    simp only [parentExpr,sumExpr_value,Expr.value,Wire.eval,Op.eval,Sum.elim_inl,Sum.elim_inr]
    calc
      _ = ∑ i : Fin l.width × Fin r.width, a i.1*b i.2*d.2.2 i k :=
        Equiv.sum_comp finProdFinEquiv.symm (fun i => a i.1*b i.2*d.2.2 i k)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp [polynomialState,tensorValue,a,b,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

instance indexFintype : (t : Shape) → Fintype t.Index
  | .leaf a _ => inferInstanceAs (Fintype (Fin a))
  | .join _ l r => by
    letI := indexFintype l
    letI := indexFintype r
    exact inferInstanceAs (Fintype (l.Index × r.Index))

def monomialWeight {R : Type*} [CommRing R] (t : Shape) : (t.Var → R) → t.Index → R :=
  match t with
  | .leaf _ _ => fun x i => x i
  | .join _ l r => fun x i => (monomialWeight l (x ∘ Sum.inl) i.1)*(monomialWeight r (x ∘ Sum.inr) i.2)

theorem polynomialState_expansion {R : Type*} [CommRing R] (t : Shape) (d : t.Tables R)
    (x : t.Var → R) :
    polynomialState t d x = ∑ i : t.Index, monomialWeight t x i • state t d i := by
  induction t with
  | leaf => rfl
  | join w l r hl hr =>
    let μ := tensorMap d.2.2
    change μ (polynomialState l d.1 _) (polynomialState r d.2.1 _) = _
    rw [hl,hr,μ.map_sum₂]
    change _ = ∑ i : l.Index × r.Index, (_ * _) • μ (state l d.1 i.1) (state r d.2.1 i.2)
    rw [Fintype.sum_prod_type]
    simp only [map_sum,map_smul,LinearMap.smul_apply,← mul_smul,mul_comm]

/-- A2's division-free arithmetic circuit on every literal leaf input.
Its polynomial is the explicit coefficient sum. The root has width one,
and its sole integral scale factor costs at most one additional gate. -/
theorem fraction_tree_scalar_circuit (O K S : Type*) [CommRing O] [IsDomain O] [ValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] [CommRing S] (φ : O →+* S)
    (t : Shape) (hw : t.width = 1) (d : t.Tables K) (root : Fin t.width) (P : t.Index → O)
    (hint : ∀ x, state t d x root = algebraMap O K (P x)) :
    ∃ c : Circuit S t.Var Unit, c.gates ≤ 3*t.tableEntries+1 ∧ ∀ x : t.Var → S,
      c.run x () = ∑ i : t.Index, monomialWeight t x i * φ (P i) := by
  obtain ⟨C,a,_,hr⟩ := fraction_tree_descent O K t d root P hint
  let Q := mapTables φ t C
  let c : Circuit S t.Var Unit := .seq (compileTree t Q) (.gate .mul (.inl root) (.inr (φ (a root))))
  refine ⟨c, Nat.add_le_add_right (compileTree_gate_bound t Q) 1, ?_⟩
  intro x
  have hroot (j : Fin t.width) : j = root := by
    apply Fin.ext
    have h1 := j.isLt
    have h2 := root.isLt
    omega
  have hval (i : t.Index) : state t Q i root * φ (a root) = φ (P i) := by
    have he := hr S φ i
    rw [Finset.sum_eq_single root] at he
    · exact he
    · intro j _ hne; exact (hne (hroot j)).elim
    · simp
  change (compileTree t Q).run x root * φ (a root) = _
  rw [compileTree_run,polynomialState_expansion,Finset.sum_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply,smul_eq_mul,mul_assoc,hval]

#print axioms Expr.compile_value
#print axioms Expr.compile_ops
#print axioms sumExpr_value
#print axioms sumExpr_ops
#print axioms compileTree_gate_bound
#print axioms compileTree_run
#print axioms polynomialState_expansion
#print axioms fraction_tree_scalar_circuit

end Paper7.TreeDescent
