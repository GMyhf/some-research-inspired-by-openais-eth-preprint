import Paper7.TruthComposition

/-! In the fixed-width C1 encoding a primary input is an addressable
wire. Its occurrence does not introduce a gate variable in the CNF.
A table with g entries has exactly g non-input records. -/

namespace Paper7.CircuitEncoding
open SharedCircuit
variable {I J : Type} {n m : ℕ}

abbrev Wire (I : Type) (n : ℕ) := I ⊕ Fin n

inductive Op (I : Type) (n : ℕ) where
  | constant (b : Bool)
  | unary (f : Bool→Bool) (a : Wire I n)
  | binary (f : Bool→Bool→Bool) (a b : Wire I n)

def Op.parents : Op I n → List (Wire I n)
  | .constant _ => []
  | .unary _ i => [i]
  | .binary _ i j => [i,j]

theorem Op.fanin (g : Op I n) : g.parents.length≤2 := by cases g <;> simp [parents]

def Op.apply (g : Op I n) (v : Wire I n→Bool) : Bool :=
  match g with
  | .constant b => b
  | .unary f i => f (v i)
  | .binary f i j => f (v i) (v j)

def Op.value (x : I→Bool) (g : Op I n) (old : Fin n→Bool) := g.apply (Sum.elim x old)

theorem Op.congr (g : Op I n) (v w : Wire I n→Bool)
    (agree : ∀i∈g.parents,v i=w i) : g.apply v=g.apply w := by
  cases g with
  | constant b => rfl
  | unary f i => exact congrArg f (agree i (by simp [parents]))
  | binary f i j => rw [apply,apply,agree i (by simp [parents]),agree j (by simp [parents])]

def Op.rename (f : Wire I n→Wire J m) : Op I n → Op J m
  | .constant b => .constant b
  | .unary op a => .unary op (f a)
  | .binary op a b => .binary op (f a) (f b)

theorem Op.renamed (g : Op I n) (f : Wire I n→Wire J m) (y : Wire J m→Bool) :
    (g.rename f).apply y=g.apply (y∘f) := by cases g <;> rfl

def env (p : Program (Op I) n) (x : I→Bool) := Sum.elim x (p.run (Op.value x))

structure Circuit (I : Type) where
  gates : ℕ
  table : Program (Op I) gates
  output : Wire I gates

def Circuit.eval (p : Circuit I) (x : I→Bool) := env p.table x p.output

def lift (s : Wire I n) : Wire I (n+1) := s.map id Fin.succ

structure Removed (I : Type) (n : ℕ) where
  count : ℕ
  table : Program (Op I) count
  wire : Fin n→Wire I count

def noninputs : {n : ℕ} → Program (TruthCNF.Gate I) n → ℕ
  | _,.empty => 0
  | _,.push p (.input _) => noninputs p
  | _,.push p _ => noninputs p+1

def remove : {n : ℕ} → Program (TruthCNF.Gate I) n → Removed I n
  | _,.empty => ⟨0,.empty,Fin.elim0⟩
  | _,.push p g =>
    let old := remove p
    match g with
    | .input i => ⟨old.count,old.table,Fin.cases (.inl i) old.wire⟩
    | .constant b =>
      ⟨old.count+1,.push old.table (.constant b),Fin.cases (.inr 0) (lift ∘ old.wire)⟩
    | .binary f i j =>
      ⟨old.count+1,.push old.table (.binary f (old.wire i) (old.wire j)),Fin.cases (.inr 0) (lift ∘ old.wire)⟩

theorem removed_count (p : Program (TruthCNF.Gate I) n) : (remove p).count=noninputs p := by
  induction p with
  | empty => rfl
  | push p g ih => cases g <;> simp [remove,noninputs,ih]

theorem env_lift (p : Program (Op I) n) (g : Op I n) (x : I→Bool) (v : Wire I n) :
    env (.push p g) x (lift v)=env p x v := by cases v <;> rfl

theorem removed_wire (p : Program (TruthCNF.Gate I) n) (x : I→Bool) (i : Fin n) :
    env (remove p).table x ((remove p).wire i)=p.run (TruthCNF.Gate.value x) i := by
  induction p with
  | empty => exact i.elim0
  | push p g ih =>
    cases g with
    | input j => exact Fin.cases rfl ih i
    | constant b => exact Fin.cases rfl (fun j => (env_lift ..).trans (ih j)) i
    | binary f a b =>
      refine Fin.cases ?_ (fun j => (env_lift ..).trans (ih j)) i
      change f (env (remove p).table x ((remove p).wire a)) (env (remove p).table x ((remove p).wire b))=_
      rw [ih a,ih b]
      rfl

def fromTruth (c : TruthComposition.Circuit I) : Circuit I :=
  ⟨(remove c.body).count,(remove c.body).table,(remove c.body).wire c.output⟩

theorem fromTruth_exact (c : TruthComposition.Circuit I) (x : I→Bool) :
    (fromTruth c).gates=noninputs c.body ∧ (fromTruth c).eval x=c.eval x :=
  ⟨removed_count c.body,removed_wire c.body x c.output⟩

end Paper7.CircuitEncoding

#print axioms Paper7.CircuitEncoding.fromTruth_exact
