import Paper7.CircuitLanguageExplicitAddress

/-! Consecutive parser and evaluator bits are produced one at a time.
Every instruction permits arbitrary stale memory above the prefix, and
its output becomes a permanent actual cell for following gate records. -/
namespace Paper7.CircuitLanguages.Preparation.ExplicitStack
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open ResidueVerdict

inductive Test (k : ℕ) where
  | formula (f : Formula k)
  | locate (a w bound : Term k) (bit : Formula (k+1))
  | declared (a w label : Term k)

def Test.code (t : Test k) (b : Term k):Family k:=
  match t with
  | .formula f=>f.source b
  | .locate a w count bit=>ExplicitAddress.locate b a w count b bit
  | .declared a w label=>ResidueDeclared.code b label a w b
def Test.value (t : Test k) (v : Fin k→ℕ) (m : ℤ→Bool):Bool:=
  match t with
  | .formula f=>f.value v m
  | .locate a w bound bit=>
    let p:=ExplicitAddress.numeric m (a.eval v) (w.eval v)
    decide (p<bound.eval v) && bit.value (extend v p) m
  | .declared a w label=>decide (ResidueSlices.number m (a.eval v) (w.eval v)=label.eval v)
def Test.safe (t : Test k) (v : Fin k→ℕ) (b : ℕ):Prop:=
  match t with
  | .formula f=>f.safe v b
  | .locate a w bound bit=>a.eval v+w.eval v≤b ∧ bound.eval v≤b ∧ ∀i<bound.eval v,bit.safe (extend v i) b
  | .declared a w label=>a.eval v+w.eval v≤b ∧ label.eval v≤b

theorem Test.actual (t : Test k) (b : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (safe : t.safe v (b.eval v)):
    Works (b.eval v) (t.code b) b v m (t.value v m):=by
  cases t with
  | formula f=>exact ResidueVerdict.formula _ f b v m safe le_rfl
  | locate a w bound f=>exact ExplicitAddress.actual b a w bound b f v m le_rfl safe.1 safe.2.1 safe.2.2
  | declared a w label=>exact ResidueDeclared.result b label a w b v m safe.1 safe.2 le_rfl

def write (m : ℤ→Bool) (a : ℕ) (bit : Bool) (j : ℤ):=if j=(a:ℤ) then bit else m j
theorem at_cell (m : ℤ→Bool) (a : ℕ) (bit : Bool):write m a bit a=bit:=if_pos rfl
theorem earlier (m : ℤ→Bool) (a j : ℕ) (bit : Bool) (h : j<a):write m a bit j=m j:=if_neg (by omega)
theorem one (t : Test k) (b : Term k) (v : Fin k→ℕ) (m p : ℤ→Bool)
    (safe : t.safe v (b.eval v)) (initial : agree (b.eval v) p m) :
    agree (b.eval v+1) (rows 0 p ((t.code b).rows v)) (write m (b.eval v) (t.value v m)):=by
  obtain ⟨head_,keep⟩:=t.actual b v m safe p initial
  intro i small
  by_cases same:i=b.eval v
  · subst i;rw [at_cell];exact head_
  · have old:i<b.eval v:=by omega
    rw [earlier _ _ _ _ old];exact (keep i old).trans (initial i old)

def render : List (Test k)→Term k→Family k
  | [],_=>.empty
  | t::ts,b=>.seq (t.code b) (render ts (next b))
def memory (v : Fin k→ℕ) : List (Test k)→ℕ→(ℤ→Bool)→(ℤ→Bool)
  | [],_,m=>m
  | t::ts,b,m=>memory v ts (b+1) (write m b (t.value v m))
def Safe (v : Fin k→ℕ) : List (Test k)→ℕ→Prop
  | [],_=>True
  | t::ts,b=>t.safe v b ∧ Safe v ts (b+1)

theorem all_ (ts : List (Test k)) (b : Term k) (v : Fin k→ℕ) (m p : ℤ→Bool)
    (safe : Safe v ts (b.eval v)) (initial : agree (b.eval v) p m):
    agree (b.eval v+ts.length) (rows 0 p ((render ts b).rows v)) (memory v ts (b.eval v) m):=by
  induction ts generalizing b m p with
  | nil=>exact initial
  | cons a as ih=>
    have current:=one a b v m p safe.1 initial
    have next_:=ih (next b) _ _ safe.2 current
    have cell : (next b).eval v=b.eval v+1:=rfl
    rw [cell] at next_
    simp only [render,Family.rows,rows_append,List.length_cons,memory]
    rwa [show b.eval v+(as.length+1)=b.eval v+1+as.length by omega]

end Paper7.CircuitLanguages.Preparation.ExplicitStack
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitStack.all_

