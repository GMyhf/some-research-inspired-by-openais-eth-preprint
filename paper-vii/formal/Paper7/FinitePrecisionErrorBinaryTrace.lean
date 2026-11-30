import Paper7.FinitePrecisionErrorBinaryValues
import Paper7.SharedCircuit

/-! A heterogeneous-precision integer DAG is actually run on finite
binary words. A public right shift reads the old register; it is not
recomputed from an exact input that the interface did not supply. -/

namespace Paper7.NumericalPrecision.BinaryTrace
open SharedCircuit WordSimulation BinaryPanel
variable {I : Type} {P n : ℕ}

inductive Op (I : Type) (n : ℕ) where
  | input (i : I)
  | constant (z : ℤ)
  | ring (op : RingOp) (i j : Fin n)
  | shift (i : Fin n) (loss : ℕ)

def Op.integer (x : I→ℤ) (g : Op I n) (old : Fin n→ℤ) : ℤ :=
  match g with
  | .input i=>x i
  | .constant z=>z
  | .ring op i j=>arithmetic op (old i) (old j)
  | .shift i s=>old i/(2:ℤ)^s

def Op.word (x : I→BitVec P) (g : Op I n) (old : Fin n→BitVec P) : BitVec P :=
  match g with
  | .input i=>x i
  | .constant z=>BitVec.ofInt P z
  | .ring op i j=>op.eval (old i) (old j)
  | .shift i s=>old i >>> s

structure Gate (I : Type) (P n : ℕ) where
  precision : ℕ
  bounded : precision≤P
  operation : Op I n

def Gate.word (x : I→BitVec P) (g : Gate I P n) (old : Fin n→BitVec P) : BitVec P :=
  trim g.precision (g.operation.word x old)

def Gate.integer (x : I→ℤ) (g : Gate I P n) (old : Fin n→ℤ) : ℤ := g.operation.integer x old

def widths : {n : ℕ}→Program (Gate I P) n→Fin n→ℕ
  | _,.empty=>Fin.elim0
  | _,.push p g=>Fin.cases g.precision (widths p)

def Gate.Adequate (g : Gate I P n) (previous : Fin n→ℕ) : Prop :=
  match g.operation with
  | .input _ | .constant _=>True
  | .ring _ i j=>g.precision≤previous i ∧ g.precision≤previous j
  | .shift i s=>g.precision+s≤previous i

def Adequate : {n : ℕ}→Program (Gate I P) n→Prop
  | _,.empty=>True
  | _,.push p g=>Adequate p ∧ g.Adequate (widths p)

theorem Gate.word_correct (g : Gate I P n) (previous : Fin n→ℕ)
    (adequate : g.Adequate previous) (x : I→ℤ) (exact : Fin n→ℤ) (old : Fin n→BitVec P)
    (correct : ∀i,repr (old i)≡exact i [ZMOD (2:ℤ)^(previous i)]) :
    repr (g.word (fun i=>BitVec.ofInt P (x i)) old)≡g.integer x exact [ZMOD (2:ℤ)^g.precision] := by
  refine (trim_congr g.bounded _).trans ?_
  unfold Gate.integer
  cases hg:g.operation with
  | input i=>exact precision_down g.bounded (representative P (x i))
  | constant z=>exact precision_down g.bounded (representative P z)
  | ring op i j=>
    have h: g.precision≤previous i ∧ g.precision≤previous j:=by simpa [Gate.Adequate,hg] using adequate
    have left:=precision_down h.1 (correct i)
    have right:=precision_down h.2 (correct j)
    have operation:=precision_down g.bounded (ring_congr op (old i) (old j))
    apply operation.trans
    cases op with
    | add=>exact left.add right
    | sub=>exact left.sub right
    | mul=>exact left.mul right
  | shift i s=>
    have h:g.precision+s≤previous i:=by simpa [Gate.Adequate,hg] using adequate
    change repr (old i >>> s)≡exact i/(2:ℤ)^s [ZMOD (2:ℤ)^g.precision]
    rw [shift_value]
    exact public_division (precision_down h (correct i))

theorem run_correct (p : Program (Gate I P) n) (adequate : Adequate p) (x : I→ℤ) :
    ∀i,repr (p.run (Gate.word (fun i=>BitVec.ofInt P (x i))) i)≡
      p.run (Gate.integer x) i [ZMOD (2:ℤ)^(widths p i)] := by
  induction p with
  | empty=>intro i;exact i.elim0
  | push p g ih=>
    have previous:=ih adequate.1
    intro i
    refine Fin.cases ?_ (fun i=>previous i) i
    exact g.word_correct (widths p) adequate.2 x _ _ previous

#print axioms Gate.word_correct
#print axioms run_correct
end Paper7.NumericalPrecision.BinaryTrace
