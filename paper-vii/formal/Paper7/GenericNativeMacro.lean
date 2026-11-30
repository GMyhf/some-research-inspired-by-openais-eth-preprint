import Paper7.SharedCircuit

/-! A shared, typed-by-legality native straight-line language. A value
may be a dependent sum of all public types. Operations carry their
actual arity and applicability predicate; a macro is an actual DAG of
these operations, not an additional semantic oracle. -/
namespace Paper7.GenericNative
open SharedCircuit

structure Signature where
  Value : Type
  Op : Type
  arity : Op → ℕ
  eval : (o : Op) → (Fin (arity o) → Value) → Value
  legal : (o : Op) → (Fin (arity o) → Value) → Prop

inductive Port (I : Type) (n : ℕ) where
  | input : I → Port I n
  | gate : Fin n → Port I n

def Port.value {I V : Type} {n : ℕ} (x : I → V) (old : Fin n → V) : Port I n → V
  | .input i => x i
  | .gate i => old i

def Port.lift {I : Type} {n : ℕ} : Port I n → Port I (n+1)
  | .input i => .input i
  | .gate i => .gate i.succ

@[simp] theorem Port.lift_value {I V : Type} {n : ℕ} (x : I → V) (old : Fin n → V)
    (v : V) (r : Port I n) : r.lift.value x (Fin.cases v old) = r.value x old := by
  cases r <;> rfl

structure Gate (S : Signature) (I : Type) (n : ℕ) where
  op : S.Op
  args : Fin (S.arity op) → Port I n

def Gate.value {S : Signature} {I : Type} {n : ℕ} (x : I → S.Value)
    (g : Gate S I n) (old : Fin n → S.Value) : S.Value :=
  S.eval g.op (fun i => (g.args i).value x old)

def Gate.allowed {S : Signature} {I : Type} {n : ℕ} (x : I → S.Value)
    (g : Gate S I n) (old : Fin n → S.Value) : Prop :=
  S.legal g.op (fun i => (g.args i).value x old)

def Legal {S : Signature} {I : Type} (x : I → S.Value) :
    {n : ℕ} → Program (Gate S I) n → Prop
  | _,.empty => True
  | _,.push p g => Legal x p ∧ g.allowed x (p.run (Gate.value x))

structure State (S : Signature) (I J : Type) where
  size : ℕ
  body : Program (Gate S I) size
  names : J → Port I size

def State.values {S : Signature} {I J : Type} (p : State S I J) (x : I → S.Value) :
    J → S.Value := fun j => (p.names j).value x (p.body.run (Gate.value x))

structure Pack (S : Signature) (I J : Type) (n : ℕ) where
  state : State S I J
  keep : Fin n → Fin state.size

def Pack.ref {S : Signature} {I J : Type} {n : ℕ} (p : Pack S I J n) :
    Port J n → Port I p.state.size
  | .input i => p.state.names i
  | .gate i => .gate (p.keep i)

def Pack.append {S : Signature} {I J : Type} {n : ℕ} (p : Pack S I J n)
    (g : Gate S J n) : Pack S I J (n+1) where
  state := ⟨p.state.size+1,p.state.body.push ⟨g.op,fun i => p.ref (g.args i)⟩,
    fun i => (p.state.names i).lift⟩
  keep := Fin.cases 0 (fun i => (p.keep i).succ)

def append {S : Signature} {I J : Type} (seed : State S I J) :
    {n : ℕ} → Program (Gate S J) n → Pack S I J n
  | _,.empty => ⟨seed,Fin.elim0⟩
  | _,.push p g => (append seed p).append g

theorem append_size {S : Signature} {I J : Type} {n : ℕ}
    (seed : State S I J) (p : Program (Gate S J) n) :
    (append seed p).state.size=seed.size+n := by
  induction p with
  | empty => rfl
  | push p g ih => change (append seed p).state.size+1=_; rw [ih]; omega

theorem Pack.ref_value {S : Signature} {I J : Type} {n : ℕ} (p : Pack S I J n)
    (x : I → S.Value) (r : Port J n) :
    (p.ref r).value x (p.state.body.run (Gate.value x)) =
      r.value (p.state.values x) (fun i => p.state.body.run (Gate.value x) (p.keep i)) := by
  cases r <;> rfl

theorem Pack.append_values {S : Signature} {I J : Type} {n : ℕ} (p : Pack S I J n)
    (x : I → S.Value) (g : Gate S J n) : (p.append g).state.values x=p.state.values x := by
  funext i
  exact Port.lift_value ..

theorem append_values {S : Signature} {I J : Type} {n : ℕ}
    (seed : State S I J) (p : Program (Gate S J) n) (x : I → S.Value) :
    (append seed p).state.values x=seed.values x ∧
    ∀i,(append seed p).state.body.run (Gate.value x) ((append seed p).keep i)=
      p.run (Gate.value (seed.values x)) i := by
  induction p with
  | empty => exact ⟨rfl,fun i => i.elim0⟩
  | push p g ih =>
    refine ⟨(Pack.append_values _ x g).trans ih.1,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ih.2 j) i
    change S.eval g.op (fun k => ((append seed p).ref (g.args k)).value _ _)=_
    simp_rw [Pack.ref_value,ih.1,funext ih.2]
    rfl

theorem append_legal {S : Signature} {I J : Type} {n : ℕ}
    (seed : State S I J) (p : Program (Gate S J) n) (x : I → S.Value)
    (initial : Legal x seed.body) (valid : Legal (seed.values x) p) :
    Legal x (append seed p).state.body := by
  induction p with
  | empty => exact initial
  | push p g ih =>
    refine ⟨ih valid.1,?_⟩
    change S.legal g.op (fun k => ((append seed p).ref (g.args k)).value _ _)
    simp_rw [Pack.ref_value,(append_values seed p x).1,funext (append_values seed p x).2]
    exact valid.2

structure Macro (S : Signature) (J : Type) where
  size : ℕ
  body : Program (Gate S J) size
  result : Port J size

def Macro.value {S : Signature} {J : Type} (m : Macro S J) (x : J → S.Value) : S.Value :=
  m.result.value x (m.body.run (Gate.value x))

def Macro.insert {S : Signature} {I J : Type} (m : Macro S J) (seed : State S I J) :
    State S I Unit :=
  let p := append seed m.body
  ⟨p.state.size,p.state.body,fun _ => p.ref m.result⟩

theorem Macro.insert_size {S : Signature} {I J : Type} (m : Macro S J)
    (seed : State S I J) : (m.insert seed).size=seed.size+m.size := by
  change (append seed m.body).state.size=seed.size+m.size
  exact append_size seed m.body

theorem Macro.insert_value {S : Signature} {I J : Type} (m : Macro S J)
    (seed : State S I J) (x : I → S.Value) :
    (m.insert seed).values x ()=m.value (seed.values x) := by
  change ((append seed m.body).ref m.result).value x
    ((append seed m.body).state.body.run (Gate.value x))=_
  rw [Pack.ref_value,(append_values seed m.body x).1,funext (append_values seed m.body x).2]
  rfl

#print axioms append_values
#print axioms append_legal
#print axioms Macro.insert_value
end Paper7.GenericNative
