import Paper7.SharedCircuit

namespace Paper7.BooleanExpressions

open SharedCircuit

inductive Expr (I : Type*) where
  | input (i : I)
  | constant (b : Bool)
  | not (a : Expr I)
  | and (a b : Expr I)
  | or (a b : Expr I)

variable {I : Type*}

def Expr.eval (x : I → Bool) : Expr I → Bool
  | .input i => x i
  | .constant b => b
  | .not a => !(a.eval x)
  | .and a b => a.eval x && b.eval x
  | .or a b => a.eval x || b.eval x

/-- The exact NAND instruction charge of the recursive compiler. Leaves are
charged as real input/constant instructions; the Boolean connectives cost
one, two and three NAND instructions respectively. -/
def Expr.charge : Expr I → ℕ
  | .input _ => 1
  | .constant _ => 1
  | .not a => a.charge+1
  | .and a b => a.charge+b.charge+2
  | .or a b => a.charge+b.charge+3

def Expr.map {J : Type*} (f : I → J) : Expr I → Expr J
  | .input i => .input (f i)
  | .constant b => .constant b
  | .not a => .not (a.map f)
  | .and a b => .and (a.map f) (b.map f)
  | .or a b => .or (a.map f) (b.map f)

theorem Expr.eval_map {J : Type*} (f : I → J) (e : Expr I) (x : J → Bool) :
    (e.map f).eval x = e.eval (x ∘ f) := by
  induction e <;> simp_all [Expr.map,Expr.eval]

theorem Expr.charge_map {J : Type*} (f : I → J) (e : Expr I) :
    (e.map f).charge = e.charge := by
  induction e <;> simp_all [Expr.map,Expr.charge]

def all : List (Expr I) → Expr I
  | [] => .constant true
  | a::rest => .and a (all rest)

theorem all_eval (es : List (Expr I)) (x : I → Bool) :
    (all es).eval x = true ↔ ∀ e ∈ es, e.eval x = true := by
  induction es with
  | nil => simp [all,Expr.eval]
  | cons e es ih => simp [all,Expr.eval,ih]

theorem all_charge (es : List (Expr I)) :
    (all es).charge = (es.map Expr.charge).sum + 2*es.length+1 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [all,Expr.charge,ih]; omega

structure Built (I : Type*) (n : ℕ) where
  length : ℕ
  body : Program (BoolGate I) length
  old : Fin n → Fin length
  output : Fin length

def build (e : Expr I) {n : ℕ} (p : Program (BoolGate I) n) : Built I n :=
  match e with
  | .input i => ⟨n+1,.push p (.input i),Fin.succ,0⟩
  | .constant b => ⟨n+1,.push p (.constant b),Fin.succ,0⟩
  | .not a =>
      let r := build a p
      ⟨r.length+1,.push r.body (.nand r.output r.output),fun i => (r.old i).succ,0⟩
  | .and a b =>
      let l := build a p
      let r := build b l.body
      ⟨r.length+2,
        .push (.push r.body (.nand (r.old l.output) r.output)) (.nand 0 0),
        fun i => (r.old (l.old i)).succ.succ,0⟩
  | .or a b =>
      let l := build a p
      let r := build b l.body
      ⟨r.length+3,
        .push (.push (.push r.body (.nand (r.old l.output) (r.old l.output)))
          (.nand r.output.succ r.output.succ)) (.nand 1 0),
        fun i => (r.old (l.old i)).succ.succ.succ,0⟩

theorem build_length (e : Expr I) {n : ℕ} (p : Program (BoolGate I) n) :
    (build e p).length = n+e.charge := by
  induction e generalizing n with
  | input i => rfl
  | constant b => rfl
  | not a ih => simp [build, Expr.charge, ih, Nat.add_assoc]
  | and a b ia ib => simp [build, Expr.charge, ia, ib, Nat.add_assoc]
  | or a b ia ib => simp [build, Expr.charge, ia, ib, Nat.add_assoc]

theorem build_correct (e : Expr I) {n : ℕ} (p : Program (BoolGate I) n) (x : I → Bool) :
    (∀ i, (build e p).body.run (BoolGate.interpret x) ((build e p).old i) =
      p.run (BoolGate.interpret x) i) ∧
    (build e p).body.run (BoolGate.interpret x) (build e p).output = e.eval x := by
  induction e generalizing n with
  | input i => exact ⟨fun _ => rfl,rfl⟩
  | constant b => exact ⟨fun _ => rfl,rfl⟩
  | not a ih =>
    obtain ⟨ho,hv⟩ := ih p
    constructor
    · exact ho
    · change (!(_ && _)) = (!a.eval x)
      rw [hv]
      simp
  | and a b ia ib =>
    obtain ⟨la,lv⟩ := ia p
    obtain ⟨ra,rv⟩ := ib (build a p).body
    constructor
    · intro i
      change (build b (build a p).body).body.run (BoolGate.interpret x)
        ((build b (build a p).body).old ((build a p).old i)) = _
      rw [ra,la]
    · change (!(!(_ && _) && !(_ && _))) = (a.eval x && b.eval x)
      rw [ra,lv,rv]
      simp
  | or a b ia ib =>
    obtain ⟨la,lv⟩ := ia p
    obtain ⟨ra,rv⟩ := ib (build a p).body
    constructor
    · intro i
      change (build b (build a p).body).body.run (BoolGate.interpret x)
        ((build b (build a p).body).old ((build a p).old i)) = _
      rw [ra,la]
    · change (!(!(_ && _) && !(_ && _))) = (a.eval x || b.eval x)
      simp only [Program.run, Fin.cases_succ]
      rw [ra,lv,rv]
      cases a.eval x <;> cases b.eval x <;> rfl

theorem expression_circuit (e : Expr I) :
    ∃ (n : ℕ) (p : Program (BoolGate I) n) (out : Fin n),
      n = e.charge ∧ ∀ x, p.run (BoolGate.interpret x) out = e.eval x := by
  let r := build e .empty
  exact ⟨r.length,r.body,r.output,by simpa [r] using build_length e .empty,
    fun x => (build_correct e .empty x).2⟩

#print axioms build_length
#print axioms build_correct
#print axioms expression_circuit
#print axioms Expr.eval_map
#print axioms Expr.charge_map
#print axioms all_eval
#print axioms all_charge

end Paper7.BooleanExpressions
