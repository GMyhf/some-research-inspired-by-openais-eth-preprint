import Paper7.AtomicProcessingProgram
import Paper7.AtomicProcessingBlock
import Paper7.BooleanSection
import Paper7.FinitePrecisionDepth

/-! Bitwise integer output and the ordinary polynomial representation of any
table on the literal Boolean input cube. No input-table construction is free. -/
namespace Paper7.AtomicProcessing
open WordSimulation SharedCircuit BinaryPanel FinitePrecision
open scoped BigOperators

def pack {I : Type} {n : ℕ} (p b : ℕ) (outputs : Fin b → Fin n) : Code (Register I n p) p :=
  accumulate b (fun j => bind .mul (BinaryPanel.literal p ((2:ℤ)^j.val)) (slotWord (.inr (outputs j))))

theorem pack_run {I : Type} {n : ℕ} (p b : ℕ) (ports : Fin b→Fin n) (raw : I→Bool) (old : Fin n→Bool) :
    (pack p b ports).run (wires p raw old) = enc p (∑j : Fin b, (2:ℤ)^j.val*(old (ports j)).toNat) := by
  apply sum_run
  intro j
  exact bind_run .mul _ _ _ (literal_run _ _) (read_word p raw old (.inr (ports j)))

theorem pack_cost {I : Type} {n : ℕ} (p b : ℕ) (ports : Fin b→Fin n) :
    (pack (I:=I) p b ports).gates≤p+b*gateBudget p+b*(p+gateBudget p) := by
  apply (sum_cost _ _).trans
  apply Nat.add_le_add_left
  have hd (j : Fin b) : (bind .mul (BinaryPanel.literal p ((2:ℤ)^j.val))
      (slotWord (I:=I) (.inr (ports j)))).gates≤p+gateBudget p := by
    simpa only [literal_cost,slotWord,Block.gates,Nat.add_zero] using
      bind_cost .mul (BinaryPanel.literal p ((2:ℤ)^j.val)) (slotWord (I:=I) (.inr (ports j)))
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hd j))

theorem integer_output {r w n : ℕ} (p b : ℕ) (P : Program (BoolGate (Address r w)) n)
    (out : Fin b→Fin n) (x : Fin r→ℕ) (fit : ∀i,x i<2^w) :
    ((simulate p P).seq (pack p b out)).run (fun a => enc w (x a.1) a.2) =
      enc p (∑j : Fin b, (2:ℤ)^j.val*
        (P.run (BoolGate.interpret (fun a => (x a.1).testBit a.2.val)) (out j)).toNat) := by
  let bitsIn := fun a : Address r w => (x a.1).testBit a.2.val
  change (pack _ _ _).run ((suffix p P).run ((bank r w p).run _)) = _
  rw [bank_values _ _ _ _ fit]
  rw [show (fun a : Address r w × Fin p => enc p (((x a.1.1).testBit a.1.2.val).toNat : ℤ) a.2) =
    (fun a => enc p ((bitsIn a.1).toNat : ℤ) a.2) from rfl,suffix_values,pack_run]

def pointBits {I : Type} (x : Box (fun _ : I => 2)) (i : I) := decide ((x i).val=1)
def cubePoint {I : Type} (x : I →Bool) : Box (fun _ : I => 2) :=
  fun i => ⟨(x i).toNat,by change (x i).toNat<2; cases x i <;> decide⟩

theorem cube_point {I : Type} (x : Box (fun _ : I => 2)) : cubePoint (pointBits x)=x := by
  funext i; apply Fin.ext
  have h := (x i).isLt
  change (decide ((x i).val=1)).toNat=(x i).val
  rcases (show (x i).val=0 ∨ (x i).val=1 by change (x i).val<2 at h; omega) with t|t <;> simp [t]

theorem exposed_zero {I : Type} [Fintype I] [DecidableEq I] (p : ℕ)
    (f : Box (fun _ : I => 2) → FinitePrecision.Word p) : precisionDepth p f=0 := by
  have gate : WordGate (fun _ : I => 2) p f := by
    let t := fun b : I→Bool => ((f (cubePoint b)).val : ℤ)
    let polynomial := BooleanSection.interpolate t
    have hpoly : evaluateWord p polynomial=f := by
      funext a
      have hx : (fun i => ((a i).val:ℤ))=fun i => BooleanSection.bitValue (R:=ℤ) (pointBits a i) := by
        funext i
        have h : (a i).val<2 := (a i).isLt
        rcases (show (a i).val=0 ∨ (a i).val=1 by omega) with hz|hz <;>
          simp [pointBits,BooleanSection.bitValue,hz]
      rw [evaluateWord,hx]
      have same := congrFun (BooleanSection.evaluate_interpolate t) (pointBits a)
      change MvPolynomial.eval _ polynomial=t (pointBits a) at same
      rw [same]
      simp [t,cube_point]
    exact hpoly ▸ polynomial_wordGate p polynomial
  exact Nat.eq_zero_of_le_zero ((precisionDepth_le_iff _ _ _).mpr (wordGate_local 0 gate))

end Paper7.AtomicProcessing
