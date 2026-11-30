import Paper7.WordSimulationArithmetic
import Mathlib.Data.BitVec

/-! Complete two-word bit circuits for finite ring arithmetic. Input nodes and
all AND-inverter gates come from a concrete finite graph. -/

namespace Paper7.WordSimulation

open Std.Sat
open Std.Tactic.BVDecide.BVExpr.bitblast
open Arithmetic

structure Atoms (α : Type) [Hashable α] [DecidableEq α] (n : ℕ) where
  graph : AIG α
  port : Fin n → graph.Ref

def declareAtoms {α : Type} [Hashable α] [DecidableEq α] : (n : ℕ) → (Fin n → α) → Atoms α n
  | 0, _ => ⟨.empty, Fin.elim0⟩
  | n+1, names =>
    let tail := declareAtoms n (fun i => names i.succ)
    let res := tail.graph.mkAtom (names 0)
    ⟨res.aig, Fin.cases res.ref (fun i => (tail.port i).cast (AIG.mkAtom_le_size ..))⟩

theorem declareAtoms_size {α : Type} [Hashable α] [DecidableEq α] (n : ℕ) (names : Fin n → α) :
    (declareAtoms n names).graph.decls.size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [declareAtoms, AIG.mkAtom, ih]

theorem declareAtoms_correct {α : Type} [Hashable α] [DecidableEq α] (n : ℕ) (names : Fin n → α)
    (a : α → Bool) (j : Fin n) : AIG.denote a ⟨(declareAtoms n names).graph,
      (declareAtoms n names).port j⟩ = a (names j) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · change AIG.denote a ((declareAtoms n _).graph.mkAtom _) = _
      rw [AIG.denote_mkAtom]
    · let t := declareAtoms n (fun u => names u.succ)
      change AIG.denote a ⟨(t.graph.mkAtom (names 0)).aig,
        (t.port i).cast (AIG.mkAtom_le_size t.graph (names 0))⟩ = _
      exact (AIG.LawfulOperator.denote_cast_entry (f := AIG.mkAtom) (input := names 0)
        (assign := a) (h := AIG.mkAtom_le_size t.graph (names 0)) ⟨t.graph, t.port i⟩).trans (ih _ i)

def refVector {α : Type} [Hashable α] [DecidableEq α] {g : AIG α} (f : Fin w → g.Ref) :
    AIG.RefVec g w where
  refs := Vector.ofFn (fun i => AIG.Fanin.mk (f i).gate (f i).invert)
  hrefs := by intro i hi; simpa using (f ⟨i, hi⟩).hgate

@[simp] theorem refVector_get {α : Type} [Hashable α] [DecidableEq α] {g : AIG α}
    (f : Fin w → g.Ref) (i : ℕ) (hi : i < w) : (refVector f).get i hi = f ⟨i, hi⟩ := by
  simp [refVector, AIG.RefVec.get]

/-- Binary words use little-endian bit wires. -/
def bitWord (a : Word w) : BitVec w := (BitVec.ofBoolListLE (List.ofFn a)).cast (by simp)

def bits (b : BitVec w) : Word w := fun i => b.getLsbD i

@[simp] theorem bitWord_digit (a : Word w) (i : Fin w) : (bitWord a).getLsbD i = a i := by
  have h : i.val < (List.ofFn a).length := by simpa only [List.length_ofFn] using i.isLt
  rw [bitWord, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h]
  exact List.getElem_ofFn h

@[simp] theorem bitWord_bits (b : BitVec w) : bitWord (bits b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact bitWord_digit (bits b) ⟨i, hi⟩

@[simp] theorem bits_bitWord (a : Word w) : bits (bitWord a) = a := funext (bitWord_digit a)

inductive RingOp where
  | add | sub | mul
  deriving DecidableEq

namespace RingOp

def eval (op : RingOp) (a b : BitVec w) : BitVec w := match op with
  | .add => a+b | .sub => a-b | .mul => a*b

def extra (op : RingOp) (w : ℕ) := match op with
  | .add => 12*w | .sub => 24*w | .mul => (w+1)*(15*w)

def emit {α : Type} [Hashable α] [DecidableEq α] (op : RingOp) (g : AIG α)
    (u : AIG.BinaryRefVec g w) : AIG.RefVecEntry α w := match op with
  | .add => blastAdd g u | .sub => blastSub g u | .mul => blastMul g u

theorem emit_cost {α : Type} [Hashable α] [DecidableEq α] (op : RingOp) (g : AIG α)
    (u : AIG.BinaryRefVec g w) : (op.emit g u).aig.decls.size ≤ g.decls.size+op.extra w := by
  cases op
  · exact add_cost g u
  · exact sub_cost g u
  · exact mul_cost g u

theorem emit_correct {α : Type} [Hashable α] [DecidableEq α] (op : RingOp) (g : AIG α)
    (u : AIG.BinaryRefVec g w) (a b : BitVec w) (x : α → Bool)
    (ha : ∀ i hi, AIG.denote x ⟨g, u.lhs.get i hi⟩ = a.getLsbD i)
    (hb : ∀ i hi, AIG.denote x ⟨g, u.rhs.get i hi⟩ = b.getLsbD i) (j : Fin w) :
    AIG.denote x ⟨(op.emit g u).aig, (op.emit g u).vec.get j j.isLt⟩ = (op.eval a b).getLsbD j := by
  cases op
  · exact denote_blastAdd g a b x u ha hb j j.isLt
  · exact denote_blastSub g a b x u ha hb j j.isLt
  · exact denote_blastMul g a b x u ha hb j j.isLt

def twoWords (w : ℕ) : AIG.BinaryRefVec (declareAtoms (w+w) id).graph w :=
  ⟨refVector (fun i => (declareAtoms (w+w) id).port (Fin.castAdd w i)),
   refVector (fun i => (declareAtoms (w+w) id).port (Fin.natAdd w i))⟩

def block {I : Type} (op : RingOp) (l r : Fin w → I) : Block I (Fin w) :=
  let result := op.emit (declareAtoms (w+w) id).graph (twoWords w)
  .aig result.aig (Fin.addCases l r) (fun j => result.vec.get j j.isLt)

theorem block_cost {I : Type} (op : RingOp) (l r : Fin w → I) :
    (op.block l r).gates ≤ (w+w+1)+op.extra w := by
  simpa only [block, Block.gates, declareAtoms_size] using op.emit_cost _ (twoWords w)

theorem block_correct {I : Type} (op : RingOp) (l r : Fin w → I) (a : I → Bool) :
    (op.block l r).run a = bits (op.eval (bitWord (a ∘ l)) (bitWord (a ∘ r))) := by
  funext j
  apply op.emit_correct
  · intro i hi
    simp only [twoWords, refVector_get, declareAtoms_correct, Function.comp_apply, id_eq,
      bitWord_digit _ (⟨i, hi⟩ : Fin w), Fin.addCases_left]
  · intro i hi
    simp only [twoWords, refVector_get, declareAtoms_correct, Function.comp_apply, id_eq,
      bitWord_digit _ (⟨i, hi⟩ : Fin w), Fin.addCases_right]

end RingOp
end Paper7.WordSimulation

#print axioms Paper7.WordSimulation.declareAtoms_size
#print axioms Paper7.WordSimulation.declareAtoms_correct
#print axioms Paper7.WordSimulation.bitWord_bits
#print axioms Paper7.WordSimulation.RingOp.block_cost
#print axioms Paper7.WordSimulation.RingOp.block_correct
