import Paper7.AlgebraPermissionBlockCircuit
import Paper7.AlgebraPermissionDecoder

/-! The successive block decoder is a single shared Boolean circuit. Its
quotient state is carried once, each earlier literal is retained, and all
casts of the physical input use downward wires only. -/

namespace Paper7.PermissionDecoderCircuit

open PermissionBlockFeatures PermissionBlockCircuit PermissionResidueCircuit
open BinaryPanel (enc)
open WordSimulation (Block)
open scoped Classical

def width (s w : ℕ) : ℕ → ℕ
  | 0 => w
  | d+1 => width s w d + cap s

theorem width_eq (s w d : ℕ) : width s w d = w + d*cap s := by
  induction d with
  | zero => simp [width]
  | succ d ih => rw [width,ih,Nat.succ_mul,Nat.add_assoc]

abbrev Port (s w d : ℕ) := Fin d × Fin s × Fin w

def batch (s w : ℕ) : (d : ℕ) → Block (Fin (width s w d)) (Port s w d)
  | 0 => .wire (fun p => p.1.elim0)
  | d+1 =>
    let n := width s w d
    let save : Block (BinaryPanel.Port (s+1) n) (Fin s × Fin w) :=
      .wire (fun p => (p.1.castSucc,⟨p.2.val,
        p.2.isLt.trans_le (by dsimp only [n]; rw [width_eq]; omega : w ≤ n)⟩))
    let next : Block (BinaryPanel.Port (s+1) n) (Port s w d) :=
      .seq (.wire (fun i => (Fin.last s,i))) (batch s w d)
    .seq (block s n) ((Block.fork save next).project
      (fun p => Fin.cases (.inl p.2) (fun j => .inr (j,p.2)) p.1))

theorem cost (s w d q : ℕ) (room : width s w d ≤ q) :
    (batch s w d).gates ≤ d*price s q := by
  induction d with
  | zero => simp [batch,Block.gates]
  | succ d ih =>
    simp only [batch,Block.gates,Block.gates_project,Nat.zero_add]
    rw [Nat.succ_mul,Nat.add_comm (d*price s q)]
    apply Nat.add_le_add (PermissionBlockCircuit.cost _ _ _ room)
    apply ih
    exact (Nat.le_add_right _ _).trans room

theorem run (s w d x : ℕ) (p : Port s w d) :
    (batch s w d).run (enc (width s w d) x) p = enc w ((x.testBit (s*p.1.val+p.2.1.val)).toNat : ℤ) p.2.2 := by
  induction d generalizing x with
  | zero => exact p.1.elim0
  | succ d ih =>
    rcases p with ⟨j,b,i⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · change (block s (width s w d)).run (enc (width s w d + cap s) (x:ℤ)) (b.castSucc,_) = _
      rw [PermissionBlockCircuit.run,channel_bit]
      change enc (width s w d) _ _ = enc w ((x.testBit (s*0+b.val)).toNat : ℤ) _
      simp only [Nat.mul_zero,Nat.zero_add,target]
      simpa only [zero_add,one_mul,pow_zero] using extract (p := width s w d) (a := 0)
        (by rw [width_eq];omega) (((x.testBit b.val).toNat:ℕ):ℤ) i
    · have all : (fun i : Fin (width s w d) => (block s (width s w d)).run
          (enc (width s w (d+1)) x) (Fin.last s,i)) = enc (width s w d) ((x/2^s:ℕ):ℤ) := by
        funext i
        simpa only [channel_quotient,target] using PermissionBlockCircuit.run s (width s w d) x (Fin.last s) i
      change (batch s w d).run (fun i => (block s (width s w d)).run _ (Fin.last s,i)) (j,b,i) = _
      rw [all,ih]
      change enc w (((((x/2^s).testBit (s*j.val+b.val)).toNat):ℕ):ℤ) i =
        enc w (((x.testBit (s*(j.val+1)+b.val)).toNat):ℤ) i
      rw [Nat.testBit_div_two_pow,show (s*j.val+b.val)+s = s*(j.val+1)+b.val by ring]

#print axioms cost
#print axioms run

end Paper7.PermissionDecoderCircuit
