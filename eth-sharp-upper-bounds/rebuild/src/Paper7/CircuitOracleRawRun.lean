import Paper7.CircuitOracleRawWriter
import Paper7.CircuitOracleUniqueness

/-! From the ordinary input configuration to a genuinely submitted
complete raw address and the stopped, oracle-dependent answer bit. -/

namespace Paper7.CircuitLanguages.Relativized.RawWriter
open WordSimulation.MultiTape ReductionLanguages

theorem scan_ofFn (M : Machine q k) (C : Config q k 2) (i n : ℕ) (x : Fin n→Bool)
    (present : ∀j : Fin n,C.tape M.port ((i+j.val:ℕ):ℤ) 1=true)
    (payload : ∀j : Fin n,C.tape M.port ((i+j.val:ℕ):ℤ) 0=x j) :
    M.scan C i n=List.ofFn x := by
  induction n generalizing i with
  | zero => simp [Machine.scan]
  | succ n ih =>
    rw [Machine.scan,List.ofFn_succ]
    have p := present 0
    have v := payload 0
    simp only [Fin.val_zero,Nat.add_zero] at p v
    rw [p,if_pos rfl,v]
    congr 1
    apply ih
    · intro j
      simpa only [Fin.val_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using present j.succ
    · intro j
      simpa only [Fin.val_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using payload j.succ

theorem complete_query (x : Input) :
    machine.scan (copyingAt x x.1) 0 (x.1+1)=false::List.ofFn x.2 := by
  rw [Machine.scan]
  change false::machine.scan (copyingAt x x.1) 1 x.1=_
  congr 1
  apply scan_ofFn
  · intro j
    have bound : ((1+j.val:ℕ):ℤ)≤x.1 := by have hj := j.isLt; omega
    have pos : (0:ℤ)<((1+j.val:ℕ):ℤ) := by omega
    have eq : ((1+j.val:ℕ):ℤ)-1=(j.val:ℤ) := by omega
    change (if ((1+j.val:ℕ):ℤ)=0 then _ else if 0<((1+j.val:ℕ):ℤ) ∧ ((1+j.val:ℕ):ℤ)≤x.1 then _ else false)=_
    rw [if_neg pos.ne',if_pos ⟨pos,bound⟩,eq]
    simp [sourceCell,j.isLt]
  · intro j
    have bound : ((1+j.val:ℕ):ℤ)≤x.1 := by have hj := j.isLt; omega
    have pos : (0:ℤ)<((1+j.val:ℕ):ℤ) := by omega
    have eq : ((1+j.val:ℕ):ℤ)-1=(j.val:ℤ) := by omega
    change (if ((1+j.val:ℕ):ℤ)=0 then _ else if 0<((1+j.val:ℕ):ℤ) ∧ ((1+j.val:ℕ):ℤ)≤x.1 then _ else false)=_
    rw [if_neg pos.ne',if_pos ⟨pos,bound⟩,eq]
    simp [sourceCell,j.isLt]

theorem copied (A : Word→Bool) (x : Input) (t : ℕ) (valid : t≤x.1) :
    machine.execute A 0 (machine.initial x) (1+t)=copyingAt x t := by
  induction t with
  | zero =>
    change machine.tick A 0 (machine.initial x)=_
    rw [Machine.tick,operation]
    exact first x
  | succ t ih =>
    have inside : t<x.1 := valid
    rw [show 1+(t+1)=(1+t)+1 by omega,Machine.execute_add,ih inside.le]
    change machine.tick A (0+(1+t)) (copyingAt x t)=_
    rw [Machine.tick,operation]
    have yes : WordSimulation.MultiTape.read (copyingAt x t) (.inr (0,1))=true := by
      simp [WordSimulation.MultiTape.read,copyingAt,sourceCell,inside]
    have op : instruction (WordSimulation.MultiTape.read (copyingAt x t))=
        .localOp (emit (WordSimulation.MultiTape.read (copyingAt x t)) (WordSimulation.MultiTape.read (copyingAt x t) (.inr (0,0))) true) := by
      change (if WordSimulation.MultiTape.read (copyingAt x t) (.inr (0,1)) then _ else _)=_
      rw [yes]; rfl
    rw [op]
    exact copy_next x t inside

theorem submitted (A : Word→Bool) (x : Input) :
    let C := machine.execute A 0 (machine.initial x) (x.1+2)
    machine.command C=.halt ∧ machine.readout C=A (false::List.ofFn x.2) := by
  dsimp only
  rw [show x.1+2=(1+x.1)+1 by omega,Machine.execute_add,copied A x x.1 le_rfl]
  let C := copyingAt x x.1
  change machine.command (machine.tick A (0+(1+x.1)) C)=.halt ∧
    machine.readout (machine.tick A (0+(1+x.1)) C)=_
  have ended : WordSimulation.MultiTape.read C (.inr (0,1))=false := by
    simp [C,WordSimulation.MultiTape.read,copyingAt,sourceCell]
  have op : machine.command C=.ask (finish (WordSimulation.MultiTape.read C) false)
      (finish (WordSimulation.MultiTape.read C) true) := by
    rw [operation]
    change (if WordSimulation.MultiTape.read C (.inr (0,1)) then _ else _)=_
    rw [ended]; rfl
  have len : 0+(1+x.1)=x.1+1 := by omega
  rw [Machine.tick,op,len,complete_query]
  cases ans : A (false::List.ofFn x.2) <;> constructor <;>
    first | (rw [operation]; rfl) | (rw [Machine.readout,operation]; rfl)

end Paper7.CircuitLanguages.Relativized.RawWriter
#print axioms Paper7.CircuitLanguages.Relativized.RawWriter.submitted
