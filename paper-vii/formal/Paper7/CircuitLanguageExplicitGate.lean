import Paper7.CircuitLanguageExplicitStack
import Paper7.CircuitEncodingFile

/-! Evaluation of the original six-bit gate header, including unary and
constant records with unused address fields and arbitrary two-input
truth tables. Prior gates use the source's newest-first wire indices. -/
namespace Paper7.CircuitLanguages.Preparation.ExplicitGate
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree ResidueVerdict ExplicitStack

def offset (a : Term k) (n : ℕ):=a.plus (.constant n)
def stride (i : Term k):=(.constant 6 : Term k).times i
def one : Term k:=.constant 1
def start (base_ i : Term k):=base_.plus (stride i)
def previous (base_ i : Term k):Formula k:=.branch i (.constant 0) (.fixed true) (.bit ((start base_ i).minus one))

def named (y base_ w i p : Term k):Formula k:=
  .branch ((next p).minus w) (.constant 0) (.bit (y.plus p))
    (.bit (offset (start base_ ((i.minus one).minus (p.minus w))) 4))

def namedBit (m : ℤ→Bool) (y b w i p : ℕ):=if p<w then m (y+p:ℕ) else m (b+6*(i-1-(p-w))+4:ℕ)
theorem named_value (y base_ w i p : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) :
    (named y base_ w i p).value v m=namedBit m (y.eval v) (base_.eval v) (w.eval v) (i.eval v) (p.eval v):=by
  simp only [named,namedBit,UniformTableau.branch_value,UniformTableau.bit_value,offset,start,stride,one,Term.times_value,
    next,Term.plus,Term.minus,Term.eval,Bin.eval,Nat.sub_eq_zero_iff_le,Nat.succ_le_iff]

theorem named_safe (y b w i p : Term k) (v : Fin k→ℕ) (N : ℕ)
    (input_ : y.eval v+w.eval v≤N) (prior : b.eval v+6*i.eval v≤N) (right_ : p.eval v<w.eval v+i.eval v):
    (named y b w i p).safe v N:=by
  unfold named Formula.safe Formula.tree
  simp only [next,Term.minus,Term.plus,Term.eval,Bin.eval,Nat.sub_eq_zero_iff_le,Nat.succ_le_iff]
  split
  · rename_i h;change y.eval v+p.eval v<N;omega
  · rename_i h
    change b.eval v+6*(i.eval v-1-(p.eval v-w.eval v))+4<N
    omega

def applyOp {α : Type} (choose : α→α→α→α) (f : α) (t u a b c d x y : α):α:=
  choose t (choose u f (choose x (choose y d c) (choose y b a))) (choose u (choose x b a) a)

def admissible {α : Type} (choose : α→α→α→α) (yes no : α) (t u xo yo : α):α:=
  choose t (choose u no (choose xo yo no)) (choose u xo yes)

def bitAt (a : Term k) (i : ℕ):Formula k:=.bit (offset a i)
def truth (a h : Term k):Formula k:=
  applyOp Formula.choose (.fixed false) (bitAt a 0) (bitAt a 1) (bitAt a 2) (bitAt a 3) (bitAt a 4) (bitAt a 5)
    (bitAt h 2) (bitAt h 3)
def good (a h base_ i : Term k):Formula k:=
  Formula.binary (· && ·) (previous base_ i) (admissible Formula.choose (.fixed true) (.fixed false) (bitAt a 0)
    (bitAt a 1) (bitAt h 0) (bitAt h 1))

def cells (w i base_ y a width : Term k):List (Test k):=
  let h:=start base_ i
  let px:=offset a 6
  let py:=px.plus width
  let bound:=w.plus i
  let fetch:=named y.up base_.up w.up i.up (ResidueSlices.index k)
  [.locate px width bound (.fixed true),.locate py width bound (.fixed true),.locate px width bound fetch,
   .locate py width bound fetch,.formula (truth a h),.formula (good a h base_ i)]

structure Record where
  t : Bool
  u : Bool
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  x : ℕ
  y : ℕ

def fetch (m : ℤ→Bool) (a width : ℕ):Record:=
  ⟨m (a+0:ℕ),m (a+1:ℕ),m (a+2:ℕ),m (a+3:ℕ),m (a+4:ℕ),m (a+5:ℕ),
   ExplicitAddress.numeric m (a+6) width,ExplicitAddress.numeric m (a+6+width) width⟩
def mux (x y z : Bool):Bool:=if x then y else z
def Record.result (r : Record) (x y : Bool):=applyOp mux false r.t r.u r.a r.b r.c r.d x y
def Record.legal (r : Record) (ox oy : Bool):=admissible mux true false r.t r.u ox oy

theorem op_value (a h : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (B : ℕ):
    (truth a h).value v m=(fetch m (a.eval v) B).result (m (h.eval v+2:ℕ)) (m (h.eval v+3:ℕ)):=by
  simp only [truth,applyOp,Formula.choose_value,UniformTableau.bit_value,bitAt,offset,Term.plus,Term.eval,Bin.eval]
  rfl

theorem good_value (a h base_ i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (B : ℕ):
    (good a h base_ i).value v m=((if i.eval v=0 then true else m (base_.eval v+6*i.eval v-1:ℕ)) &&
      (fetch m (a.eval v) B).legal (m (h.eval v+0:ℕ)) (m (h.eval v+1:ℕ))):=by
  simp only [good,previous,admissible,Formula.binary_value,Formula.choose_value,UniformTableau.branch_value,
    UniformTableau.bit_value,bitAt,offset,one,start,stride,Term.times_value,Term.plus,Term.minus,Term.eval,Bin.eval]
  rfl

end Paper7.CircuitLanguages.Preparation.ExplicitGate
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitGate.good_value
