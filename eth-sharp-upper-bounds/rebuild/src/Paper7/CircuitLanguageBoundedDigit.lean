import Paper7.CircuitOracleCounterPower
import Paper7.WordMultiTapeCounterBounds

/-! A binary field is decoded most-significant bit first under a unary
cap. Credit is spent for each additional output unit. An overlong or
excessive numeral sets an explicit error counter and never enlarges the
value past the cap, even on an invalid description. -/
namespace Paper7.CircuitLanguages.Preparation.Bounded
open WordSimulation.MultiTape.CounterCode
open WordSimulation.MultiTape.CounterCode.Stmt
abbrev Tape := Store Bool 10

def frame (s : Tape) (v credit err tmp : ℕ) : Tape := {s with reg:=fun i =>
  if i=3 then err else if i=4 then credit else if i=5 then v else if i=7 then tmp else s.reg i}

def pay : Stmt Bool 10 := .cond 4 (.inc 3) (.seq (.dec 4) (.inc 5))
def roll : Stmt Bool 10 := .seq (.dec 7) (.seq (.inc 5) pay)
def digit (b : Bool) : Stmt Bool 10 := .seq (move 5 7) (.seq (.loop 7 roll) (if b then pay else .skip))

theorem pay_zero (s : Tape) (v err tmp : ℕ) :
    Does pay (frame s v 0 err tmp) 2 (frame s v 0 (err+1) tmp) := by
  let t := frame s v 0 err tmp
  have eq : t.set 3 (t.reg 3+1)=frame s v 0 (err+1) tmp := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [t,frame,Store.set,update]
    · rfl
  have I : Does (.inc 3) t 1 (t.set 3 (t.reg 3+1)) := Does.inc .. 
  exact eq ▸ Does.yes (show t.reg 4=0 from rfl) I

theorem pay_pos (s : Tape) (v r err tmp : ℕ) :
    Does pay (frame s v (r+1) err tmp) 3 (frame s (v+1) r err tmp) := by
  let t := frame s v (r+1) err tmp
  let a := t.set 4 (t.reg 4-1)
  have D : Does (.dec 4) t 1 a := Does.dec .. 
  have I : Does (.inc 5) a 1 (a.set 5 (a.reg 5+1)) := Does.inc .. 
  have eq : a.set 5 (a.reg 5+1)=frame s (v+1) r err tmp := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [a,t,frame,Store.set,update]
    · rfl
  exact eq ▸ Does.no (show t.reg 4≠0 from Nat.succ_ne_zero _) (Does.seq D I)

theorem paid (s : Tape) (v r err tmp : ℕ) :
    ∃t≤3,Does pay (frame s v r err tmp) t (frame s (v+min 1 r) (r-1) (err+(1-r)) tmp) := by
  cases r with
  | zero => exact ⟨2,by decide,by simpa using pay_zero s v err tmp⟩
  | succ r => exact ⟨3,le_rfl,by simpa [Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le r))] using pay_pos s v r err tmp⟩

theorem rolled (s : Tape) (v r err j : ℕ) :
    ∃t≤5,Does roll (frame s v r err (j+1)) t (frame s (v+1+min 1 r) (r-1) (err+(1-r)) j) := by
  let start := frame s v r err (j+1)
  let a := start.set 7 (start.reg 7-1)
  have D : Does (.dec 7) start 1 a := Does.dec .. 
  have I : Does (.inc 5) a 1 (a.set 5 (a.reg 5+1)) := Does.inc .. 
  have entry : a.set 5 (a.reg 5+1)=frame s (v+1) r err j := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [a,start,frame,Store.set,update]
    · rfl
  rw [entry] at I
  obtain ⟨p,le,P⟩ := paid s (v+1) r err j
  exact ⟨1+(1+p),by omega,Does.seq D (Does.seq I P)⟩

theorem doubled (s : Tape) (v r err : ℕ) :
    ∃t≤9*v+2,Does (.seq (move 5 7) (.loop 7 roll)) (frame s v r err 0) t
      (frame s (v+min v r) (r-v) (err+(v-r)) 0) := by
  let start := frame s v r err 0
  have M := Stmt.moved start (5:Fin 10) 7 (by decide)
  have entry : (start.set 5 0).set 7 (start.reg 7+start.reg 5)=frame s 0 r err v := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [start,frame,Store.set,update]
    · rfl
  rw [entry] at M
  let path := fun j => let used := v-j;frame s (used+min used r) (r-used) (err+(used-r)) j
  have descent (j : ℕ) (small : j<v) : ∃t≤5,Does roll (path (j+1)) t (path j) := by
    let u := v-(j+1)
    have diff : v-j=u+1 := by dsimp only [u];omega
    obtain ⟨p,le,P⟩ := rolled s (u+min u r) (r-u) (err+(u-r)) j
    refine ⟨p,le,?_⟩
    change Does roll _ p (frame s ((v-j)+min (v-j) r) (r-(v-j)) (err+(v-j-r)) j)
    rw [diff]
    convert P using 2 <;> dsimp only [path,u] <;> omega
  obtain ⟨u,ub,U⟩ := bounded_countdown (7:Fin 10) roll path v 5 (fun _ _ => rfl) descent
  have looped : Does (.loop 7 roll) (frame s 0 r err v) u (frame s (v+min v r) (r-v) (err+(v-r)) 0) := by
    simpa [path] using U
  exact ⟨3*v+1+u,by omega,Does.seq M looped⟩

theorem updated (s : Tape) (b : Bool) (v r err : ℕ) :
    ∃t≤9*v+5,Does (digit b) (frame s v r err 0) t
      (frame s (v+min (v+b.toNat) r) (r-(v+b.toNat)) (err+(v+b.toNat-r)) 0) := by
  obtain ⟨t,le,H⟩ := doubled s v r err
  cases H with
  | seq M L =>
    rename_i n middle m
    cases b with
    | false =>
      refine ⟨n+(m+1),by omega,?_⟩
      simpa [digit,Nat.add_assoc] using Does.seq M (Does.seq L (Does.skip _))
    | true =>
      obtain ⟨u,ub,U⟩ := paid s (v+min v r) (r-v) (err+(v-r)) 0
      have result := Does.seq M (Does.seq L U)
      refine ⟨n+(m+u),by omega,?_⟩
      simp only [digit,if_true,Bool.toNat_true]
      convert result using 2 <;> omega

end Paper7.CircuitLanguages.Preparation.Bounded
#print axioms Paper7.CircuitLanguages.Preparation.Bounded.updated
