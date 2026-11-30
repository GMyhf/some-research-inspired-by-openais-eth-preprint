import Paper7.CircuitLanguagePaddingPrinter

/-! Measure the padded word, compute its exact least integer root,
recover the candidate source length, recompute the original height,
and place the height discrepancy on the physical error register. -/
namespace Paper7.CircuitLanguages.Preparation.Padded
open Relativized Counter CountBank ReductionLanguages WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def rootStart (k : ℕ) := (copyAdd (11:Fin 13) 12 5).seq (RootMachine.search k)
def rootFee (n k : ℕ) := 7*n+2+RootMachine.time n k
theorem root_run (n k : ℕ) :
    ∃t≤rootFee n k,Does (rootStart k) (bank n 0 0 (empty [])) t (bank n (Fields.root k n) 0 (empty [])) := by
  let s:=bank n 0 0 (empty [])
  have cp:=copied s (11:Fin 13) 12 5 (by decide) (by decide) (by decide) rfl
  have eq : s.set 12 (s.reg 12+s.reg 11)=bank n 0 n (empty []) := by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [s,bank,outer,Placement.fill,layout,empty,Store.set,update,WordSimulation.MultiTape.Placement.Layout.prefix]
    · rfl
  rw [eq] at cp
  obtain ⟨t,le,path⟩:=RootMachine.finished n k
  exact ⟨_,Nat.add_le_add_left le _,Does.seq cp path⟩

def lower : Stmt Bool 13:=(Stmt.dec 10).seq (.dec 10)
def seed : Stmt Bool 13:=(copyAdd 10 0 5).seq ((add 0 2).seq (.inc 6))
def getHeight (k : ℕ) := seed.seq (lift (PowerCounter.raised (k+1)))
def fund (k m : ℕ) := 7*m+2+(2+1+1)+PowerCounter.clock (m+2) (k+1)
def powered (n m h : ℕ) := bank n m 0 (PowerCounter.frame (empty []) (m+2) h 0)
def checked (m left err saved n : ℕ) (out : Word) := bank 0 left n (PowerCounter.frame (empty out) (m+2) err saved)
def compare : Stmt Bool 13 := (copyAdd 11 12 5).seq ((copyAdd 10 7 5).seq (consume 11 6))
def compareFee (n m : ℕ) := 7*n+2+(7*m+2+(3*n+1))

theorem decreased (n r : ℕ) : Does lower (bank n r 0 (empty [])) 2 (bank n (r-2) 0 (empty [])) := by
  let s:=bank n r 0 (empty [])
  let a:=s.set 10 (r-1)
  have eq : a.set 10 (a.reg 10-1)=bank n (r-2) 0 (empty []) := by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [s,a,bank,outer,Placement.fill,layout,empty,Store.set,update,WordSimulation.MultiTape.Placement.Layout.prefix];omega
    · rfl
  rw [←eq];exact Does.seq (Does.dec s (10:Fin 13)) (Does.dec a (10:Fin 13))

theorem power_run (n m k : ℕ) : Does (getHeight k) (bank n m 0 (empty [])) (fund k m) (powered n m (Padding.height k m)) := by
  let s:=bank n m 0 (empty [])
  let a:=s.set 0 (s.reg 0+s.reg 10)
  let b:=a.set 0 (a.reg 0+2)
  have cp:=copied s (10:Fin 13) 0 5 (by decide) (by decide) (by decide) rfl
  have inc:=added a (0:Fin 13) 2
  have one : Does (.inc 6) b 1 (b.set 6 (b.reg 6+1)):=Does.inc b (6:Fin 13)
  have eq : b.set 6 (b.reg 6+1)=powered n m 1 := by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [powered,a,b,s,bank,outer,Placement.fill,layout,empty,Store.set,update,
        WordSimulation.MultiTape.Placement.Layout.prefix,PowerCounter.frame]
    · rfl
  rw [eq] at one
  exact Does.seq (Does.seq cp (Does.seq inc one)) (placed (PowerCounter.powered (empty []) (m+2) (k+1)) n m 0)

theorem compared (n m h : ℕ) : Does compare (powered n m h) (compareFee n m) (checked m m (h-n) m n []) := by
  let s:=powered n m h
  let a:=s.set 12 (s.reg 12+s.reg 11)
  let b:=a.set 7 (a.reg 7+a.reg 10)
  have copyN:=copied s (11:Fin 13) 12 5 (by decide) (by decide) (by decide) rfl
  have copyM:=copied a (10:Fin 13) 7 5 (by decide) (by decide) (by decide) rfl
  have sub:=consumed b 11 6 (by decide)
  have eq : (b.set 11 0).set 6 (b.reg 6-b.reg 11)=checked m m (h-n) m n [] := by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [b,a,s,powered,checked,bank,outer,Placement.fill,layout,empty,Store.set,update,
        WordSimulation.MultiTape.Placement.Layout.prefix,PowerCounter.frame]
    · rfl
  rw [eq] at sub
  exact Does.seq copyN (Does.seq copyM sub)

def checkSize (k : ℕ) := (((CountBank.measureInput.thenDo (.arith (rootStart k))).thenDo (.arith lower)).thenDo (.arith (getHeight k))).thenDo (.arith compare)
def shapeFee (k n : ℕ) := let m:=Padding.originalLength k n
  (2*n+1)+1+rootFee n k+1+2+1+fund k m+1+compareFee n m

theorem shaped (k : ℕ) (x : Input) (A : Word→Bool) :
    let n:=x.1
    let m:=Padding.originalLength k n
    let s:=checked m m (Padding.height k m-n) m n []
    Runs (checkSize k) x A Data.empty ⟨0,s.reg,[]⟩ (shapeFee k n) := by
  let n:=x.1
  let r:=Fields.root k n
  let m:=Padding.originalLength k n
  obtain ⟨t,le,path⟩:=root_run n k
  have R:=run_more (run_arith x A (0:ℤ) path) le
  have L:=run_arith x A (0:ℤ) (decreased n r)
  have P:=run_arith x A (0:ℤ) (power_run n m k)
  have C:=run_arith x A (0:ℤ) (compared n m (Padding.height k m))
  have all:=run_join (run_join (run_join (run_join (CountBank.raw_length x A) R) L) P) C
  exact all

theorem dominates (k n : ℕ) : n≤Padding.height k (Padding.originalLength k n) := (Fields.minima k n).1.trans
  (Nat.pow_le_pow_left (show Fields.root k n≤Fields.root k n-2+2 by omega) _)

end Paper7.CircuitLanguages.Preparation.Padded
#print axioms Paper7.CircuitLanguages.Preparation.Padded.shaped
