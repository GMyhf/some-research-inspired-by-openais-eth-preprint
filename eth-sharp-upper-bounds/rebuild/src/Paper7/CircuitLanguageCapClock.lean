import Paper7.CircuitLanguageBoundedField
import Paper7.CircuitLanguageShortHeader

/-! Construct the polynomial guard from the physically measured unary
padding d. The numeric cap d^k is obtained by the counted multiplier;
zero padding and arbitrary invalid descriptions have the same bound. -/
namespace Paper7.CircuitLanguages.Preparation.CapClock
open Relativized Counter WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
open ShortHeader

def code (k : ℕ) : Stmt Bool 10 := .seq (.inc 6) (.seq (PowerCounter.raised k) (move 6 4))
def time (d k : ℕ) := 1+(PowerCounter.clock d k+(3*d^k+1))

theorem delivered (out : Word) (d B err k : ℕ) :
    let s : Bounded.Tape := ⟨shape d 0 B err,out⟩
    Does (code k) s (time d k) (Bounded.tape s B ⟨0,d^k,err⟩) := by
  let s : Bounded.Tape := ⟨shape d 0 B err,out⟩
  have I : Does (.inc 6) s 1 (s.set 6 (s.reg 6+1)) := Does.inc .. 
  have init : s.set 6 (s.reg 6+1)=PowerCounter.frame s d 1 0 := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [s,PowerCounter.frame,shape,Store.set,update]
    · rfl
  rw [init] at I
  have P := PowerCounter.powered s d k
  let t := PowerCounter.frame s d (d^k) 0
  have M := Stmt.moved t (6:Fin 10) 4 (by decide)
  have end_ : (t.set 6 0).set 4 (t.reg 4+t.reg 6)=Bounded.tape s B ⟨0,d^k,err⟩ := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [s,t,PowerCounter.frame,shape,Bounded.tape,Bounded.frame,Store.set,update]
    · rfl
  rw [end_] at M
  exact Does.seq I (Does.seq P M)

theorem clock_mono (d e k : ℕ) (small : d≤e) : PowerCounter.clock d k≤PowerCounter.clock e k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have pv := Nat.pow_le_pow_left small k
    apply Nat.add_le_add ih
    unfold PowerCounter.charge
    gcongr

theorem bounded_time (d k : ℕ) :
    time d k≤1+((k+1)*(10*(d+1)+6)*(d+1)^k+(3*(d+1)^k+1)) := by
  have clock_ := (clock_mono d (d+1) k (Nat.le_succ _)).trans (PowerCounter.clock_bound (d+1) k (Nat.succ_pos _))
  have growth : d^k≤(d+1)^k := Nat.pow_le_pow_left (Nat.le_succ d) k
  unfold time
  omega

def offset (e : ℕ) (a : Bounded.Acc) : Bounded.Acc := {a with errors:=e+a.errors}

theorem fold_offset (e : ℕ) (a : Bounded.Acc) (w : Word) :
    w.foldl Bounded.add (offset e a)=offset e (w.foldl Bounded.add a) := by
  induction w generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    have eq : Bounded.add (offset e a) b=offset e (Bounded.add a b) := by simp [Bounded.add,offset,Nat.add_assoc]
    rw [eq,ih]

end Paper7.CircuitLanguages.Preparation.CapClock
#print axioms Paper7.CircuitLanguages.Preparation.CapClock.delivered
#print axioms Paper7.CircuitLanguages.Preparation.CapClock.bounded_time
