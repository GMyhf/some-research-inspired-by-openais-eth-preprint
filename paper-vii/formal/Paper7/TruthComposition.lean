import Paper7.TruthCNF
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Paper7.TruthComposition

open SharedCircuit TruthCNF

variable {I : Type}

def remap {n m : ℕ} (f : Fin n → Fin m) : TruthCNF.Gate I n → TruthCNF.Gate I m
  | .input i => .input i
  | .constant b => .constant b
  | .binary op i j => .binary op (f i) (f j)

theorem remap_value {n m : ℕ} (f : Fin n → Fin m) (g : TruthCNF.Gate I n)
    (x : I → Bool) (v : Fin m → Bool) : (remap f g).value x v=g.value x (v ∘ f) := by
  cases g <;> rfl

structure Appended (I : Type) (n m : ℕ) where
  length : ℕ
  body : Program (TruthCNF.Gate I) length
  old : Fin n → Fin length
  fresh : Fin m → Fin length

def append {n : ℕ} (p : Program (TruthCNF.Gate I) n) :
    {m : ℕ} → Program (TruthCNF.Gate I) m → Appended I n m
  | _, .empty => ⟨n,p,id,Fin.elim0⟩
  | _, .push q g =>
    let t := append p q
    ⟨t.length+1,.push t.body (remap t.fresh g),fun i => (t.old i).succ,
      Fin.cases 0 (fun i => (t.fresh i).succ)⟩

theorem append_length {n m : ℕ} (p : Program (TruthCNF.Gate I) n)
    (q : Program (TruthCNF.Gate I) m) : (append p q).length=n+m := by
  induction q with
  | empty => rfl
  | push q g ih => simp only [append,ih]; omega

theorem append_correct {n m : ℕ} (p : Program (TruthCNF.Gate I) n)
    (q : Program (TruthCNF.Gate I) m) (x : I → Bool) :
    (∀ i, (append p q).body.run (TruthCNF.Gate.value x) ((append p q).old i)=
      p.run (TruthCNF.Gate.value x) i) ∧
    (∀ i, (append p q).body.run (TruthCNF.Gate.value x) ((append p q).fresh i)=
      q.run (TruthCNF.Gate.value x) i) := by
  induction q with
  | empty => exact ⟨fun _ => rfl,fun i => Fin.elim0 i⟩
  | push q g ih =>
    obtain ⟨ho,hn⟩ := ih
    refine ⟨ho,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => hn j) i
    change (remap (append p q).fresh g).value x ((append p q).body.run (TruthCNF.Gate.value x))=_
    rw [remap_value]
    have he : (append p q).body.run (TruthCNF.Gate.value x) ∘ (append p q).fresh=
        q.run (TruthCNF.Gate.value x) := funext hn
    rw [he]
    rfl

structure Circuit (I : Type) where
  length : ℕ
  body : Program (TruthCNF.Gate I) length
  output : Fin length

def Circuit.eval (c : Circuit I) (x : I → Bool) : Bool := c.body.run (TruthCNF.Gate.value x) c.output

def constant (b : Bool) : Circuit I := ⟨1,.push .empty (.constant b),0⟩

def combine (op : Bool → Bool → Bool) (p q : Circuit I) : Circuit I :=
  let t := append p.body q.body
  ⟨t.length+1,.push t.body (.binary op (t.old p.output) (t.fresh q.output)),0⟩

theorem combine_length (op : Bool → Bool → Bool) (p q : Circuit I) :
    (combine op p q).length=p.length+q.length+1 := by
  simp [combine,append_length]

theorem combine_eval (op : Bool → Bool → Bool) (p q : Circuit I) (x : I → Bool) :
    (combine op p q).eval x=op (p.eval x) (q.eval x) := by
  change op ((append p.body q.body).body.run (TruthCNF.Gate.value x)
      ((append p.body q.body).old p.output))
    ((append p.body q.body).body.run (TruthCNF.Gate.value x)
      ((append p.body q.body).fresh q.output))=_
  rw [(append_correct p.body q.body x).1,(append_correct p.body q.body x).2]
  rfl

def all : List (Circuit I) → Circuit I
  | [] => constant true
  | c::cs => combine (· && ·) c (all cs)

theorem all_length (cs : List (Circuit I)) :
    (all cs).length=(cs.map Circuit.length).sum+cs.length+1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [all,combine_length,ih,List.map_cons,List.sum_cons,List.length_cons]; omega

theorem all_eval (cs : List (Circuit I)) (x : I → Bool) :
    (all cs).eval x=true ↔ ∀ c∈cs, c.eval x=true := by
  induction cs with
  | nil => simp [all,constant,Circuit.eval,Program.run,TruthCNF.Gate.value]
  | cons c cs ih => simp [all,combine_eval,ih]

def ofExpr (e : BooleanExpressions.Expr I) : Circuit I :=
  let t := BooleanExpressions.build e .empty
  ⟨t.length,TruthCNF.ofNand t.body,t.output⟩

theorem ofExpr_length (e : BooleanExpressions.Expr I) : (ofExpr e).length=e.charge := by
  exact (BooleanExpressions.build_length e .empty).trans (Nat.zero_add _)

theorem ofExpr_eval (e : BooleanExpressions.Expr I) (x : I → Bool) :
    (ofExpr e).eval x=e.eval x := by
  unfold ofExpr Circuit.eval
  rw [TruthCNF.ofNand_correct]
  exact (BooleanExpressions.build_correct e .empty x).2

#print axioms append_length
#print axioms append_correct
#print axioms all_length
#print axioms all_eval
#print axioms ofExpr_eval

end Paper7.TruthComposition
