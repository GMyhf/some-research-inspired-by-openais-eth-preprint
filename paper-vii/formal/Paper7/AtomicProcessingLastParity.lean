import Paper7.AtomicProcessingProgram
import Paper7.AtomicProcessingBlock

/-! For a one-bit answer, the last bit of each canonical word is acquired
by ordinary full-width parity after its w-1 low digits have been decoded.
Running the tails in parallel with the retained-bank circuit uses the same
phase schedule and at most a second copy of its measured decoder work. -/
namespace Paper7.AtomicProcessing
open WordSimulation BinaryPanel PermissionBlockFeatures PermissionResidueCircuit
open TreeDescent PermissionChartCircuit

def rest (p : ℕ) : (ss : List ℕ) → WordSimulation.Block (Fin (inputWidth p ss)) (Fin p)
  | [] => .wire id
  | s::ss => .seq ((PermissionBlockCircuit.block s (inputWidth p ss)).project (fun i => (Fin.last s,i)))
      (rest p ss)

theorem rest_value (p : ℕ) (ss : List ℕ) (n : ℕ) :
    (rest p ss).run (enc (inputWidth p ss) n) = enc p ((n/2^ss.sum:ℕ):ℤ) := by
  induction ss generalizing n with
  | nil => simp [rest,WordSimulation.Block.run,inputWidth]
  | cons s ss ih =>
    have feed : (fun i : Fin (inputWidth p ss) =>
        (PermissionBlockCircuit.block s (inputWidth p ss)).run (enc (inputWidth p ss+cap s) (n:ℤ)) (Fin.last s,i)) =
        enc (inputWidth p ss) ((n/2^s:ℕ):ℤ) := by
      funext i
      simpa only [PermissionBlockCircuit.channel_quotient,target] using
        PermissionBlockCircuit.run s (inputWidth p ss) n (Fin.last s) i
    change (rest p ss).run (fun i => (PermissionBlockCircuit.block s (inputWidth p ss)).run
      (enc (inputWidth p ss+cap s) (n:ℤ)) (Fin.last s,i))=_
    rw [feed,ih,Nat.div_div_eq_div_mul,←pow_add,List.sum_cons]

theorem rest_cost (p q : ℕ) (ss : List ℕ) (room : inputWidth p ss≤q) : (rest p ss).gates≤decoderFee q ss := by
  induction ss with
  | nil => simp [rest,WordSimulation.Block.gates,decoderFee]
  | cons s ss ih =>
    rw [rest,WordSimulation.Block.gates,WordSimulation.Block.gates_project]
    exact Nat.add_le_add (PermissionBlockCircuit.cost _ _ _ room) (ih ((Nat.le_add_right ..).trans room))

def parityCode (p : ℕ) : PermissionChartCircuit.Code Unit :=
  join .add (lit 1) (join .mul (lit (-1)) (hit p () 0))

theorem parity_congruence (p n : ℕ) :
    (parityCode p).run (fun _=>(n:ℤ)) () ≡ (n.testBit 0).toNat [ZMOD (2:ℤ)^p] := by
  have h := hit_run p (fun _ : Unit=>(n:ℤ)) () 0
  change 1+(-1)*(hit p () 0).run (fun _=>(n:ℤ)) () ≡ _ [ZMOD _]
  have sub := h.mul_left (-1) |>.add_left 1
  apply sub.trans
  have cast : (n:ℤ)≡0 [ZMOD 2] ↔ n%2=0 := by
    exact Int.natCast_modEq_iff (a:=n) (b:=0) (n:=2)
  by_cases e : n%2=0
  · simp [cast.mpr e,e]
  · have one : n%2=1 := by omega
    have odd : ¬((n:ℤ)≡0 [ZMOD 2]) := fun h => e (cast.mp h)
    simp [odd,one]

def finalParity (p : ℕ) : WordSimulation.Block (Fin p) (Fin p) :=
  .seq (.wire (fun j : Unit×Fin p => j.2))
    ((IntegerCircuit.compile p (parityCode p)).project (fun i => ((),i)))

theorem final_value (p n : ℕ) :
    (finalParity p).run (enc p n)=enc p ((n.testBit 0).toNat:ℤ) := by
  funext i
  change (IntegerCircuit.compile p (parityCode p)).run (IntegerCircuit.words p (fun _=> (n:ℤ))) ((),i)=_
  rw [IntegerCircuit.run]
  exact congrFun (residue (parity_congruence p n)) i

theorem final_cost (p : ℕ) : (finalParity p).gates≤2+(p+5)*gateBudget p := by
  simp only [finalParity,WordSimulation.Block.gates,WordSimulation.Block.gates_project,Nat.zero_add]
  apply (IntegerCircuit.cost _).trans_eq
  simp only [parityCode,join_cost,lit_cost,Nat.zero_add,hit_cost]

def finalDigit (p w : ℕ) : WordSimulation.Block (Fin (inputWidth p (layout w))) (Fin p) :=
  .seq (rest p (layout w)) (finalParity p)

theorem last_value (p w n : ℕ) :
    (finalDigit p w).run (enc (inputWidth p (layout w)) n)=enc p ((n.testBit w).toNat:ℤ) := by
  rw [finalDigit,WordSimulation.Block.run,rest_value,final_value,layout_sum,Nat.testBit_div_two_pow,Nat.zero_add]

theorem shared_schedule (p w : ℕ) :
    ((decode p (layout w)).fork (finalDigit p w)).gates ≤
      2*decoderFee (inputWidth p (layout w)) (layout w)+(2+(p+5)*gateBudget p) := by
  have left := decode_cost p _ (layout w) le_rfl
  have right := rest_cost p _ (layout w) le_rfl
  have fin := final_cost p
  change (decode p (layout w)).gates+((rest p (layout w)).gates+(finalParity p).gates)≤_
  omega

end Paper7.AtomicProcessing
