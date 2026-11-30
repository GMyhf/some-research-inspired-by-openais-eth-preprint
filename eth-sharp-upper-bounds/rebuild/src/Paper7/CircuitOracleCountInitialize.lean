import Paper7.CircuitOracleCountSeed
import Paper7.CircuitOracleCountCopy

/-! Initialize the loop from the original binary input. A physical
scan and rewind retain its length. The exact polynomial branching
clock is computed on scratch heads and transferred to the loop head. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CountBank
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def both (i : Fin 13) := decide (i=11 ∨ i=12)
def measureInput : Piece 13 := (Piece.ofCode (scan (fun _=>none) both)).thenDo (.ofCode (rewind 12))

theorem raw_length (x : ReductionLanguages.Input) (A : Word→Bool) :
    Runs measureInput x A Data.empty (start x.1 0) (2*x.1+1) := by
  let n := x.1
  let s : Data 13 := ⟨x.1,fun i=>if both i then x.1 else 0,[]⟩
  have first : Runs (.ofCode (scan (fun _=>none) both)) x A Data.empty s x.1 := by
    refine ⟨(0:Fin 1),?_⟩
    have blank : (sourceWord x).filterMap (fun _=>none : Bool→Option Bool)=[] := List.filterMap_eq_nil_iff.mpr (by simp)
    simpa [s,Data.empty,blank] using scan_end x A (fun _=>none) both (Data.empty : Data 13) rfl
  have next : Runs (.ofCode (rewind (12:Fin 13))) x A s (start x.1 0) x.1 := by
    have path := rewind_end x A s (12:Fin 13)
    have end_ : rewound s 12 (s.regs 12)=start x.1 0 := by
      simp +decide [rewound,s,both,start,bank,Placement.fill,outer,layout,WordSimulation.MultiTape.Placement.Layout.prefix,empty]
      funext i;fin_cases i <;> rfl
    rw [end_] at path
    refine ⟨(0:Fin 1),?_⟩
    exact path
  apply run_more (run_join first next);omega

def seedClock : Stmt Bool 13 := .seq (copyAdd 11 0 5) (.seq (add 0 2) (.inc 6))
def loadClock (k : ℕ) := seedClock.seq ((lift (PowerCounter.raised k)).seq ((move 6 10).seq (clear 0)))
def feeInit (n k : ℕ) := (7*n+2+(3+1))+(PowerCounter.clock (n+2) k+((3*(n+2)^k+1)+(2*(n+2)+1)))
def init (k : ℕ) := measureInput.thenDo (.arith (loadClock k))

theorem counted (n k : ℕ) :
    Does (loadClock k) (bank n 0 0 (empty [])) (feeInit n k) (bank n ((n+2)^k) 0 (empty [])) := by
  let a := bank n 0 0 (empty [])
  let b := a.set 0 (a.reg 0+a.reg 11)
  let c := b.set 0 (b.reg 0+2)
  let base := empty []
  let seed := bank n 0 0 (PowerCounter.frame base (n+2) 1 0)
  have C := copied a (11:Fin 13) 0 5 (by decide) (by decide) (by decide) (show a.reg 5=0 from rfl)
  have I := added b (0:Fin 13) 2
  have S : Does (.inc 6) c 1 (c.set 6 (c.reg 6+1)) := Does.inc ..
  have eq : c.set 6 (c.reg 6+1)=seed := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [a,b,c,seed,base,bank,Placement.fill,layout,outer,
        WordSimulation.MultiTape.Placement.Layout.prefix,PowerCounter.frame,empty,Store.set,update]
    · rfl
  rw [eq] at S
  have power := placed (PowerCounter.powered base (n+2) k) n 0 0
  let z := bank n 0 0 (PowerCounter.frame base (n+2) ((n+2)^k) 0)
  let t := (z.set 6 0).set 10 (z.reg 10+z.reg 6)
  have M := Stmt.moved z (6:Fin 13) 10 (by decide)
  have K := cleared t (0:Fin 13)
  have end_ : t.set 0 0=bank n ((n+2)^k) 0 (empty []) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [t,z,base,bank,Placement.fill,layout,outer,
        WordSimulation.MultiTape.Placement.Layout.prefix,PowerCounter.frame,empty,Store.set,update]
    · rfl
  rw [end_] at K
  exact Does.seq (Does.seq C (Does.seq I S)) (Does.seq power (Does.seq M K))

theorem prepared (k : ℕ) (x : ReductionLanguages.Input) (A : Word→Bool) :
    Runs (init k) x A Data.empty (start x.1 ((x.1+2)^k)) (2*x.1+1+1+feeInit x.1 k) :=
  run_join (raw_length x A) (run_arith x A 0 (counted x.1 k))

end Paper7.CircuitLanguages.Relativized.Counter.CountBank
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountBank.prepared
