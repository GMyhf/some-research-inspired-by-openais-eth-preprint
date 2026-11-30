import Paper7.DNNFOriginalPublicNameLex

/-! Sparse partition fields occupy a word of name-width plus one, and
one mode bit. Both comparison operands and all previous reachability
and gate fields lie below the output window. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer Origins.Operand

def markLimit (q : Ports ℕ) (g : ℕ):=q.end_+g*(6*q.bound)+g*(g+1)
def cutLimit (p : Ports (Term d)) (src : Term d):=(src.plus p.a).plus (.constant 2)
def cutWidth (p : Ports (Term d)):=p.a.plus (.constant 1)

structure Partition (q : Ports ℕ) (src cutoff : ℕ) (mode : Bool) (e : V≃Fin m) (G : DAG V g) (mem : ℤ→Bool):Prop extends Marked q e G mem where
  room : markLimit q g≤src
  nameWidth : q.a<q.bound
  endpoint : cutoff<2^(q.a+1)
  bitsCut : ∀j<q.a+1,mem (src+j:ℕ)=cutoff.testBit j
  modeCell : mem (src+q.a+1:ℕ)=mode

theorem Partition.up {p : Ports (Term d)} {c : Term d} {v : Fin d→ℕ}
    (X:Partition (p.values v) (c.eval v) cut mode e D mem) (i : ℕ):
    Partition (p.up.values (extend v i)) (c.up.eval (extend v i)) cut mode e D mem:=by rw [raised,Term.lifted];exact X

theorem cut_lift (p : Ports (Term d)) (c : Term d) (v : Fin d→ℕ) (i : ℕ):
    (cutLimit p.up c.up).eval (extend v i)=(cutLimit p c).eval v:=by
  change c.up.eval (extend v i)+p.a.up.eval (extend v i)+2=c.eval v+p.a.eval v+2
  rw [Term.lifted,Term.lifted]

theorem cut_room {p : Ports (Term d)} {c : Term d} {v : Fin d→ℕ} {D : DAG V g}
    (X:Partition (p.values v) (c.eval v) cut mode e D mem):
    (endGates p).eval v≤(cutLimit p c).eval v:=by
  have room:=X.room
  change p.end_.eval v+g*(6*p.bound.eval v)+g*(g+1)≤c.eval v at room
  change (endGates p).eval v≤c.eval v+p.a.eval v+2
  rw [upper_eq X.toGateMemory];omega

def nameNumber (e : V≃Fin m):Gate V J→ℕ | .lit x _=>(e x).val | _=>0
theorem name_fit (e : V≃Fin m) (z : Gate V J):nameNumber e z<2^addressWidth m:=by
  cases z with
  | lit x b=>exact (e x).isLt.trans_le (Nat.le_pow_clog (by decide) _)
  | _=>exact Nat.two_pow_pos _
theorem name_digit (e : V≃Fin m) (z : Gate V (Fin n)) (j : Fin (addressWidth m)):
    gatePins e z (.label j)=(nameNumber e z).testBit j.val:=by cases z <;> simp [gatePins,nameNumber]

def nameBit (p : Ports (Term d)) (i j : Term d):Formula d:=guarded j p.a (field p i .name j)
def cutBit (c j : Term d):Formula d:=.bit (c.plus j)

theorem name_bit {p : Ports (Term d)} {v : Fin d→ℕ} {c : Term d} {D : DAG V g} {e : V≃Fin m}
    (X:Partition (p.values v) (c.eval v) cut mode e D mem) (i j : Term d) (t : Fin g) (iv:i.eval v=t.val):
    (nameBit p i j).Yields v mem ((cutLimit p c).eval v) ((nameNumber e (D.node t)).testBit (j.eval v)):=by
  have a:p.a.eval v=addressWidth m:=X.arity
  apply guarded_value
  · intro h
    let k:Fin (addressWidth m):=⟨j.eval v,h.trans_eq a⟩
    have small:j.eval v<p.bound.eval v:=h.trans X.nameWidth
    have word:=read_pin X.toGateMemory i j t (.label k) iv rfl small
    rw [name_digit] at word;exact enlarge _ word (cut_room X)
  · intro high;rw [a] at high
    exact Nat.testBit_lt_two_pow ((name_fit e _).trans_le (Nat.pow_le_pow_right (by decide) high))

theorem cut_bit {p : Ports (Term d)} {v : Fin d→ℕ} {c : Term d} {D : DAG V g}
    (X:Partition (p.values v) (c.eval v) cut mode e D mem) (j : Term d) (small:j.eval v<(cutWidth p).eval v):
    (cutBit c j).Yields v mem ((cutLimit p c).eval v) (cut.testBit (j.eval v)):=by
  apply bit_yields
  · change c.eval v+j.eval v<c.eval v+p.a.eval v+2;change j.eval v<p.a.eval v+1 at small;omega
  · exact X.bitsCut _ small

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.name_bit
