import Paper7.AlgebraPermissionChartCircuit
import Paper7.FinitePrecisionSchedule

/-! Each chart coordinate has its actual numerator circuit and its public
exact right shift on a finite word. All these shifts fit in one layer. -/

namespace Paper7.PermissionBlockFeatures

open TreeDescent NativeComplexity PermissionChartCircuit FinitePrecision
open BinaryPanel (enc gateBudget)
open WordSimulation (Block)

def numerator : ℕ → Code Unit
  | 0 => read ()
  | j+1 =>
    .seq (numerator j) (join .mul (read ())
      (join .add (lit (2^(shiftWeight j))) (join .mul (lit (-1)) (read ()))))

theorem numerator_cost (j : ℕ) : (numerator j).gates = 3*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [numerator,Circuit.gates,join_cost,lit_cost,read_cost,ih]
    omega

theorem numerator_run (j : ℕ) (x : ℤ) :
    (numerator j).run (fun _ => x) () = deltaNumerator x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (numerator j).run (fun _=>x) () *
      (2 ^ shiftWeight j + (-1)*(numerator j).run (fun _=>x) ()) = _
    rw [ih,deltaNumerator]
    ring

theorem residue {p : ℕ} {v z : ℤ} (cong : v ≡ z [ZMOD (2:ℤ)^p]) : enc p v = enc p z := by
  apply congrArg WordSimulation.bits
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt,BitVec.toNat_ofInt]
  exact congrArg Int.toNat (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using cong.eq)

theorem representative (p : ℕ) (z : ℤ) :
    ((BitVec.ofInt p z).toNat : ℤ) ≡ z [ZMOD (2:ℤ)^p] := by
  rw [BitVec.toNat_ofInt,Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (Int.mod_modEq z (((2^p:ℕ)):ℤ))

theorem extract {p w a : ℕ} (room : w+a ≤ p) (z : ℤ) (i : Fin w) :
    enc p (2^a*z) ⟨a+i.val,by omega⟩ = enc w z i := by
  let m := (BitVec.ofInt p z).toNat
  have h : (m : ℤ) ≡ z [ZMOD (2:ℤ)^p] := representative p z
  have hm := h.of_dvd (pow_dvd_pow (2:ℤ) (by omega : w ≤ p))
  rw [←residue (h.mul_left ((2:ℤ)^a)),←residue hm]
  have nat : (2:ℤ)^a*(m:ℤ) = (((2^a*m:ℕ)) : ℤ) := by push_cast; rfl
  rw [nat]
  change (BitVec.ofInt p ((2^a*m:ℕ):ℤ)).getLsbD (a+i.val) = (BitVec.ofInt w (m:ℤ)).getLsbD i.val
  simp only [BitVec.ofInt_natCast,BitVec.getLsbD_ofNat,Nat.testBit_two_pow_mul,
    decide_eq_true i.isLt, Bool.true_and]
  simp [show a+i.val < p by omega]

def cap (s : ℕ) := 2^s - 1
def position (s w : ℕ) (j : Fin (s+1)) (i : Fin w) : Fin (w+cap s) :=
  ⟨shiftWeight j.val+i.val,by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt_succ j.isLt)
    rw [shiftWeight_eq]; unfold cap; omega⟩

def feature (s w : ℕ) (j : Fin (s+1)) : Block (Fin (w+cap s)) (Fin w) :=
  .seq (.wire (fun p => p.2))
    ((IntegerCircuit.compile (w+cap s) (numerator j.val)).project (fun i => ((),position s w j i)))

theorem feature_cost (s w : ℕ) (j : Fin (s+1)) :
    (feature s w j).gates ≤ 2 + 3*j.val*gateBudget (w+cap s) := by
  change 0 + ((IntegerCircuit.compile (w+cap s) _).project _).gates ≤ _
  rw [Nat.zero_add,Block.gates_project]
  exact (IntegerCircuit.cost _).trans_eq (by rw [numerator_cost])

theorem feature_run (s w : ℕ) (j : Fin (s+1)) (x : ℤ) :
    (feature s w j).run (enc (w+cap s) x) = enc w (deltaIter x j.val) := by
  have hh := IntegerCircuit.run (B := w+cap s) (numerator j.val) (fun _ => x)
  funext i
  change ((IntegerCircuit.compile _ _).run (IntegerCircuit.words _ (fun _=>x))) ((),position s w j i) = _
  rw [hh]
  change enc (w+cap s) ((numerator _).run (fun _=>x) ()) (position s w j i) = _
  rw [numerator_run,deltaNumerator_correct]
  apply extract
  have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt_succ j.isLt)
  rw [shiftWeight_eq]; unfold cap; omega

theorem legal (s w : ℕ) (j : Fin (s+1)) (x : ℤ) :
    2^(shiftWeight j.val) ∣ ((deltaNumerator x j.val : Word (shiftWeight j.val+w)).val) ∧
      publicShift w (shiftWeight j.val) (deltaNumerator x j.val : Word (shiftWeight j.val+w)) =
        (deltaIter x j.val : Word w) := by
  apply (wordShift_iff ..).mpr
  rw [←deltaNumerator_correct]
  have h := (ZMod.intCast_eq_intCast_iff (((deltaNumerator x j : Word (shiftWeight j+w)).val:ℕ):ℤ)
    (deltaNumerator x j) (2^(shiftWeight j+w))).mp
    (by simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val (deltaNumerator x j : Word (shiftWeight j+w)))
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

#print axioms numerator_cost
#print axioms feature_run
#print axioms feature_cost
#print axioms legal

end Paper7.PermissionBlockFeatures
