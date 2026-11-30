import Paper7.WordSimulation
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Mul
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Sub

/-! Gate upper bounds for the verified unsigned arithmetic construction in the
pinned Lean standard library. Every bound measures the reachable builder's
actual final AND-inverter graph, relative to its incoming graph. -/

namespace Paper7.WordSimulation.Arithmetic

open Std.Sat
open Std.Tactic.BVDecide.BVExpr.bitblast

variable {α : Type} [Hashable α] [DecidableEq α]

private theorem andGateLoop_cost (g : AIG α) (u : AIG.BinaryInput g) :
    (AIG.mkGateCached.go g u).aig.decls.size ≤ g.decls.size+1 := by
  dsimp only [AIG.mkGateCached.go]
  split
  · simp
  · split <;> try simp
    split
    · split <;> simp
    · simp

theorem andGate_cost (g : AIG α) (u : AIG.BinaryInput g) :
    (g.mkGateCached u).aig.decls.size ≤ g.decls.size+1 := by
  dsimp only [AIG.mkGateCached]
  split <;> apply andGateLoop_cost

theorem and_cost (g : AIG α) (u : AIG.BinaryInput g) :
    (g.mkAndCached u).aig.decls.size ≤ g.decls.size+1 := andGate_cost ..

theorem or_cost (g : AIG α) (u : AIG.BinaryInput g) :
    (g.mkOrCached u).aig.decls.size ≤ g.decls.size+1 := andGate_cost ..

theorem xor_cost (g : AIG α) (u : AIG.BinaryInput g) :
    (g.mkXorCached u).aig.decls.size ≤ g.decls.size+3 := by
  unfold AIG.mkXorCached
  dsimp only
  grind only [andGate_cost]

theorem mux_cost (g : AIG α) (u : AIG.TernaryInput g) :
    (g.mkIfCached u).aig.decls.size ≤ g.decls.size+3 := by
  unfold AIG.mkIfCached AIG.mkNotCached
  dsimp only
  grind only [and_cost, or_cost]

theorem sumBit_cost (g : AIG α) (u : FullAdderInput g) :
    (mkFullAdderOut g u).aig.decls.size ≤ g.decls.size+6 := by
  unfold mkFullAdderOut
  dsimp only
  grind only [xor_cost]

theorem carryBit_cost (g : AIG α) (u : FullAdderInput g) :
    (mkFullAdderCarry g u).aig.decls.size ≤ g.decls.size+6 := by
  unfold mkFullAdderCarry
  dsimp only
  grind only [xor_cost, and_cost, or_cost]

theorem fullAdder_cost (g : AIG α) (u : FullAdderInput g) :
    (mkFullAdder g u).aig.decls.size ≤ g.decls.size+12 := by
  unfold mkFullAdder
  dsimp only
  grind only [sumBit_cost, carryBit_cost]

theorem add_loop_cost (g : AIG α) (l r : AIG.RefVec g w) (i : ℕ) (hi : i ≤ w)
    (cin : g.Ref) (out : AIG.RefVec g i) :
    (blastAdd.go g l r i hi cin out).aig.decls.size ≤ g.decls.size+12*(w-i) := by
  unfold blastAdd.go
  dsimp only
  split
  next h =>
    refine (add_loop_cost _ _ _ _ _ _ _).trans ?_
    have ha := fullAdder_cost g ⟨l.get i h, r.get i h, cin⟩
    omega
  · simp
termination_by w-i

theorem add_cost (g : AIG α) (u : AIG.BinaryRefVec g w) :
    (blastAdd g u).aig.decls.size ≤ g.decls.size+12*w := by
  unfold blastAdd
  split <;> unfold blastAdd.blast <;> apply add_loop_cost

theorem vectorIf_loop_cost (g : AIG α) (i : ℕ) (hi : i ≤ w) (control : g.Ref)
    (l r : AIG.RefVec g w) (out : AIG.RefVec g i) :
    (AIG.RefVec.ite.go g i hi control l r out).aig.decls.size ≤ g.decls.size+3*(w-i) := by
  unfold AIG.RefVec.ite.go
  dsimp only
  split
  next h =>
    refine (vectorIf_loop_cost _ _ _ _ _ _ _).trans ?_
    have ha := mux_cost g ⟨control, l.get i h, r.get i h⟩
    omega
  · simp
termination_by w-i

theorem vectorIf_cost (g : AIG α) (u : AIG.RefVec.IfInput g w) :
    (AIG.RefVec.ite g u).aig.decls.size ≤ g.decls.size+3*w := by
  unfold AIG.RefVec.ite
  apply vectorIf_loop_cost

theorem constShift_loop_cost (g : AIG α) (l : AIG.RefVec g w) (d i : ℕ) (hi : i ≤ w)
    (out : AIG.RefVec g i) : (blastShiftLeftConst.go g l d i hi out).aig.decls.size = g.decls.size := by
  unfold blastShiftLeftConst.go
  split
  · dsimp only
    split <;> apply constShift_loop_cost
  · rfl
termination_by w-i

theorem constShift_cost (g : AIG α) (u : AIG.ShiftTarget g w) :
    (blastShiftLeftConst g u).aig.decls.size = g.decls.size := by
  unfold blastShiftLeftConst
  apply constShift_loop_cost

theorem mul_loop_cost (g : AIG α) (l r : AIG.RefVec g w) (i : ℕ) (out : AIG.RefVec g w) :
    (blastMul.go g l r i out).aig.decls.size ≤ g.decls.size+(w-i)*(15*w) := by
  unfold blastMul.go
  split
  next h =>
    have hi : w-i = (w-(i+1))+1 := by omega
    split
    · refine (mul_loop_cost _ _ _ _ _).trans ?_
      rw [hi, Nat.add_mul, Nat.one_mul]
      omega
    · dsimp only
      refine (mul_loop_cost _ _ _ _ _).trans ?_
      rw [hi, Nat.add_mul, Nat.one_mul]
      grind only [constShift_cost, vectorIf_cost, add_cost]
  · simp
termination_by w-i

theorem mul_cost (g : AIG α) (u : AIG.BinaryRefVec g w) :
    (blastMul g u).aig.decls.size ≤ g.decls.size+(w+1)*(15*w) := by
  have bound (z : AIG.BinaryRefVec g w) : (blastMul.blast g z).aig.decls.size ≤
      g.decls.size+(w+1)*(15*w) := by
    unfold blastMul.blast
    split
    · simp
    · dsimp only
      refine (mul_loop_cost _ _ _ _ _).trans ?_
      have hm := Nat.mul_le_mul_right (15*w) (Nat.sub_le w 1)
      rw [Nat.add_mul, Nat.one_mul]
      grind only [vectorIf_cost]
  unfold blastMul
  split <;> apply bound

theorem not_loop_cost (g : AIG α) (i : ℕ) (hi : i ≤ w) (out : AIG.RefVec g i)
    (l : AIG.RefVec g w) :
    (AIG.RefVec.map.go g i hi out l AIG.mkNotCached).aig.decls.size = g.decls.size := by
  unfold AIG.RefVec.map.go
  split
  · dsimp only
    apply not_loop_cost
  · rfl
termination_by w-i

theorem not_cost (g : AIG α) (l : AIG.RefVec g w) :
    (blastNot g l).aig.decls.size = g.decls.size := by
  unfold blastNot AIG.RefVec.map
  apply not_loop_cost

theorem neg_cost (g : AIG α) (l : AIG.RefVec g w) :
    (blastNeg g l).aig.decls.size ≤ g.decls.size+12*w := by
  unfold blastNeg
  dsimp only
  grind only [add_cost, not_cost]

theorem sub_cost (g : AIG α) (u : AIG.BinaryRefVec g w) :
    (blastSub g u).aig.decls.size ≤ g.decls.size+24*w := by
  unfold blastSub
  dsimp only
  grind only [add_cost, neg_cost]

end Paper7.WordSimulation.Arithmetic

#print axioms Paper7.WordSimulation.Arithmetic.andGate_cost
#print axioms Paper7.WordSimulation.Arithmetic.fullAdder_cost
#print axioms Paper7.WordSimulation.Arithmetic.vectorIf_cost
#print axioms Paper7.WordSimulation.Arithmetic.constShift_cost
#print axioms Paper7.WordSimulation.Arithmetic.add_cost
#print axioms Paper7.WordSimulation.Arithmetic.mul_cost
#print axioms Paper7.WordSimulation.Arithmetic.not_cost
#print axioms Paper7.WordSimulation.Arithmetic.neg_cost
#print axioms Paper7.WordSimulation.Arithmetic.sub_cost
