import Paper7.CountingBitWriter
import Paper7.CircuitOracleCountControllerCall

/-! Specialize the repeated two-tape-stream controller to the original
count-bit queries. Only the fixed polynomial exponent is present in
the controller. The input length and current bit index
are discovered and updated by the program on its own tapes. -/
namespace Paper7.CircuitLanguages.Relativized.CountBits.Driver
open Counter Counter.Streams

abbrev Pr := ℕ
def I (m : Pr) := CountBank.init m
def W (_m : Pr) := CountBits.writer
def code (m : Pr) := CountController.P (I m) (W m) 10
def machine (m : Pr) := Streams.machine (code m)
def beginPC (m : Pr) := CountController.right (I m).phases (W m).code.first
def endPC (m : Pr) := CountController.test (I m).phases (W m).phases
def issue (_m : Pr) (x : ReductionLanguages.Input) (j : ℕ) := writerFee x.1 j+((CountBits.address x j).length+2)
def spent (m : Pr) (x : ReductionLanguages.Input) : ℕ→ℕ
  | 0=>0 | j+1=>issue m x j+1+spent m x j

theorem scan_local {r : ℕ} (write : Bool→Option Bool) (save : Fin r→Bool) : Local (scan write save) := by
  intro i sn a b
  by_cases h : sn.present <;> simp [scan,h]

theorem rewind_local (j : Fin r) : Local (rewind j) := by
  intro i sn a b
  by_cases h : sn.zero j <;> simp [rewind,h]

theorem write_local (m : Pr) : Local (W m).code :=
  local_link (local_link (local_arith _) (local_link (scan_local _ _) (rewind_local _))) (local_arith _)

theorem init_local (m : Pr) : Local (I m).code :=
  local_link (local_link (scan_local (fun _=>none) CountBank.both) (rewind_local 12)) (local_arith (CountBank.loadClock m))

theorem lower (n j : ℕ) : CountController.lower (CountBank.start n (j+1)) 10=CountBank.start n j := by
  unfold CountController.lower CountBank.start
  congr 1
  funext i
  fin_cases i <;> simp +decide [CountBank.bank,CountBank.empty,CountBank.outer,CountBank.layout,
    WordSimulation.MultiTape.CounterCode.Stmt.Placement.fill,WordSimulation.MultiTape.Placement.Layout.prefix]

theorem reached (m : Pr) (x : ReductionLanguages.Input) (A : Word→Bool) (j : ℕ) (out : Word) (e : ℕ)
    (source : (machine m).execute A 0 ((machine m).initial x) e=active x ((CountBank.start x.1 j).atPC (beginPC m)) out) :
    ∃u ≤ issue m x j,(machine m).execute A e (active x ((CountBank.start x.1 j).atPC (beginPC m)) out) u=
      active x ((CountBank.start x.1 j).atPC (endPC m)) (A (CountBits.address x j)::out) :=
  CountController.invoked (I m) (W m) 10 (write_local m) x A (CountBank.start x.1 j) rfl (CountBits.address x j) out
    (writerFee x.1 j) e (CountBits.written x j A) source

theorem decreases (m : Pr) (x : ReductionLanguages.Input) (j : ℕ) (out : Word) (A : Word→Bool) (e : ℕ) :
    let d := CountBank.start x.1 (j+1)
    (machine m).tick A e (active x (d.atPC (endPC m)) out)=active x ((CountBank.start x.1 j).atPC (beginPC m)) out := by
  let d := CountBank.start x.1 (j+1)
  let s := d.atPC (endPC m)
  have ev : (code m).fetch s.pc (snapshot x s)=.move (CountController.advance 10 (beginPC m)) := by
    apply (CountController.test_op (I m).code (W m).code 10 (snapshot x s)).trans
    have nz : (snapshot x s).zero 10=false := by change decide (j+1=0)=false;simp
    rw [nz];rfl
  exact (edited (code m) x s out A e _ ev).trans (congrArg (fun T=>active x T out)
    ((CountController.lower_data d 10 (endPC m) (beginPC m)).trans
      (congrArg (fun t : Data 13=>t.atPC (beginPC m)) (lower x.1 j))))

theorem stopped (m : Pr) (x : ReductionLanguages.Input) (out : Word) :
    (machine m).command (active x ((CountBank.start x.1 0).atPC (endPC m)) out)=.halt := by
  let s := (CountBank.start x.1 0).atPC (endPC m)
  have ev : (code m).fetch s.pc (snapshot x s)=.stop :=
    (CountController.test_op (I m).code (W m).code 10 (snapshot x s)).trans (by rfl)
  change (Streams.machine (code m)).command (active x s out)=_
  rw [commands,ev]

end Paper7.CircuitLanguages.Relativized.CountBits.Driver
#print axioms Paper7.CircuitLanguages.Relativized.CountBits.Driver.reached
#print axioms Paper7.CircuitLanguages.Relativized.CountBits.Driver.decreases
