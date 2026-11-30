import Paper7.WordMemorySource
import Mathlib.Data.Nat.Log

/-! From the raw activity, address, read/write and data pins to the actual
memory verification bit, with generated public timestamps and canonical idle
fields. The resulting circuit accepts arbitrary input payloads in idle slots. -/
namespace Paper7.WordSimulation.PackedLog
open MemoryLog Bitonic Arithmetic

inductive SourcePin (b B : ℕ) where
  | active | write
  | addr (i : Fin b)
  | word (j : Fin B)
  deriving DecidableEq

def rawAction {b B : ℕ} (v : SourcePin b B → Bool) : Option (Access b B) :=
  if v .active then some ⟨(bitWord (fun j => v (.addr j))).toFin, v .write,
    bitWord (fun j => v (.word j))⟩ else none

def actions {b B q : ℕ} (v : Fin q × SourcePin b B → Bool) :=
  List.ofFn (fun i => rawAction (fun p => v (i,p)))

theorem pack_bit {b B t : ℕ} (a : Fin (2^(b+1))) (s : Fin (2^t)) (f : Bool) (v : BitVec B)
    (j : Fin (width b B t)) :
    bits (.ofFin (pack a s f v)) j =
      if j.val<B then v.getLsbD j.val else if j.val=B then f else
      if j.val<B+1+t then (BitVec.ofFin s).getLsbD (j.val-(B+1))
      else (BitVec.ofFin a).getLsbD (j.val-(B+1+t)) := by
  simp only [bits,pack,BitVec.ofFin_toFin,BitVec.getLsbD_cast,BitVec.getLsbD_append,BitVec.getLsbD_ofBool]
  by_cases low : j.val<B
  · rw [if_pos (show j.val<1+B by omega),if_pos low,if_pos low]
  · by_cases wr : j.val=B
    · simp [wr]
    · rw [if_neg (show ¬ j.val<1+B by omega),if_neg low,if_neg wr]
      by_cases mid : j.val<B+1+t
      · rw [if_pos (show j.val-(1+B)<t by omega),if_pos mid,Nat.add_comm 1 B]
      · rw [if_neg (show ¬ j.val-(1+B)<t by omega),if_neg mid]
        congr 1
        omega

/-- Each raw row is canonicalized bit by bit. The time and wire choices are
public. Every individual output uses at most one bounded-fan-in gate. -/
def inputGate {b B q k : ℕ} (row : Fin (slots k)) (j : Fin (width b B k)) :
    Block (Fin q × SourcePin b B) Unit :=
  if h : row.val<q then
    let i : Fin q := ⟨row.val,h⟩
    let gate (p : SourcePin b B) := Block.binary (· && ·) (i,.active) (i,p)
    if lo : j.val<B then gate (.word ⟨j.val,lo⟩)
    else if j.val=B then gate .write
    else if j.val<B+1+k then .constant (row.val.testBit (j.val-(B+1)))
    else if ad : j.val-(B+1+k)<b then gate (.addr ⟨_,ad⟩)
    else .binary (fun a _ => !a) (i,.active) (i,.active)
  else .constant ((BitVec.ofFin (encode ⟨row.val,by simpa only [slots_pow] using row.isLt⟩
    (none : Option (Access b B)))).getLsbD j.val)

theorem inputGate_cost {b B q k : ℕ} (row : Fin (slots k)) (j : Fin (width b B k)) :
    (inputGate (q := q) row j).gates ≤ 1 := by
  unfold inputGate
  repeat' split
  all_goals rfl

theorem inputGate_run {b B q k : ℕ} (v : Fin q × SourcePin b B → Bool)
    (row : Fin (slots k)) (j : Fin (width b B k)) :
    (inputGate row j).run v () = stimulus k (width b B k) (sourceRows k (actions v)) (row,j) := by
  have bound : row.val<2^k := slots_pow k ▸ row.isLt
  have mod := Nat.mod_eq_of_lt bound
  by_cases haveRow : row.val<q
  · let i : Fin q := ⟨row.val,haveRow⟩
    let pin := fun p => v (i,p)
    have atRow : (actions v)[row.val]?.join = rawAction pin := by
      simp [actions,haveRow,pin,i]
    simp only [inputGate,dif_pos haveRow,stimulus,sourceRows,atRow]
    have time (idx : ℕ) : (BitVec.ofFin (⟨row.val%2^k,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
        Fin (2^k))).getLsbD idx = row.val.testBit idx := by
      change (row.val%2^k).testBit idx = _
      rw [mod]
    have last (out : ¬ j.val-(B+1+k)<b) : j.val-(B+1+k)=b := by
      have := j.isLt
      unfold width at this
      omega
    by_cases live : pin .active = true
    · unfold rawAction
      rw [if_pos live]
      simp only [encode,entry,pack_bit,time]
      have ll : v (⟨row.val,haveRow⟩,.active) = true := live
      split <;> rename_i lo
      · simp only [Block.run,ll,Bool.true_and,bitWord_digit _ (⟨j.val,lo⟩ : Fin B)]
        rfl
      · split <;> rename_i wr
        · simp [Block.run,ll,pin,i]
        · split <;> rename_i tm
          · simp [Block.run]
          · split <;> rename_i key
            · simp only [Block.run,ll,Bool.true_and]
              exact (bitWord_digit (fun u => pin (.addr u)) ⟨_,key⟩).symm
            · simp only [Block.run,ll,Bool.not_true]
              exact (BitVec.getLsbD_of_ge (bitWord (fun u => pin (.addr u)))
                _ (by rw [last key])).symm
    · have ll : v (⟨row.val,haveRow⟩,.active) = false := Bool.eq_false_iff.mpr live
      simp only [rawAction,if_neg live,encode,entry,pack_bit,time]
      split <;> rename_i lo
      · simp [Block.run,ll,BitVec.getLsbD]
      · split <;> rename_i wr
        · simp [Block.run,ll]
        · split <;> rename_i tm
          · simp [Block.run]
          · split <;> rename_i key
            · simp [Block.run,ll,BitVec.getLsbD,idleKey,
                Nat.ne_of_gt key]
            · simp [Block.run,ll,BitVec.getLsbD,idleKey,last key]
  · have miss : (actions v)[row.val]? = none := List.getElem?_eq_none (by simpa [actions] using haveRow)
    simp [inputGate,haveRow,Block.run,stimulus,sourceRows,miss,bits,mod]

def inputBlock (b B q k : ℕ) : Block (Fin q × SourcePin b B) (Port k (width b B k)) :=
  bank (slots k) (fun i => Block.vector _ (fun j => inputGate (q := q) i j))

theorem inputBlock_correct {b B q k : ℕ} (v : Fin q × SourcePin b B → Bool) :
    (inputBlock b B q k).run v = stimulus k (width b B k) (sourceRows k (actions v)) := by
  funext z
  obtain ⟨i,j⟩ := z
  simp [inputBlock,inputGate_run]

theorem inputBlock_cost (b B q k : ℕ) :
    (inputBlock b B q k).gates ≤ slots k*width b B k := by
  simp only [inputBlock,bank_gates,Block.gates_vector]
  calc
    _ ≤ ∑ _i : Fin (slots k), ∑ _j : Fin (width b B k), 1 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => inputGate_cost i j))
    _ = _ := by simp

def depth (q : ℕ) := Nat.clog 2 (q+2)

theorem padded_size (q : ℕ) : q≤slots (depth q) ∧ slots (depth q)<2*(q+2) := by
  have enough := Nat.le_pow_clog (by decide : 1<2) (q+2)
  have below := Nat.pow_pred_clog_lt_self (by decide : 1<2) (show 1<q+2 by omega)
  change 2^(Nat.clog 2 (q+2)-1)<q+2 at below
  have positive := Nat.clog_pos (by decide : 1<2) (show 1<q+2 by omega)
  rw [slots_pow,depth]
  refine ⟨by omega,?_⟩
  rw [show Nat.clog 2 (q+2) = (Nat.clog 2 (q+2)-1)+1 by omega,pow_succ]
  omega

def sourceBlock (b B q : ℕ) : Block (Fin q × SourcePin b B) Unit :=
  .seq (inputBlock b B q (depth q)) (verify b B (depth q) (depth q))

theorem sourceBlock_correct {b B q : ℕ} (v : Fin q × SourcePin b B → Bool) :
    (sourceBlock b B q).run v () = true ↔ ordinary (fun _ => 0) (actions v) = true := by
  change (verify _ _ _ _).run ((inputBlock _ _ _ _).run v) () = true ↔ _
  rw [inputBlock_correct]
  apply source_correct
  simpa [actions] using (padded_size q).1

theorem sourceBlock_cost (b B q : ℕ) :
    let k := depth q
    let W := width b B k
    (sourceBlock b B q).gates ≤ (sort k).comparators*(14*W+1) +
      slots k*(W+2*b+3*B+10)+1 := by
  have i := inputBlock_cost b B q (depth q)
  have v := verify_cost b B (depth q) (depth q)
  change _+_≤_
  calc
    _ ≤ _ := Nat.add_le_add i v
    _ = _ := by ring

end Paper7.WordSimulation.PackedLog
#print axioms Paper7.WordSimulation.PackedLog.sourceBlock_correct
#print axioms Paper7.WordSimulation.PackedLog.sourceBlock_cost
