import Paper7.CircuitOracleThinSquareInput
import Paper7.CircuitOracleCounterExponential

/-! Compute the original nondeterministic clock, emit that many zero
cells, make four copies of the computed width into the exponential
counter and physically append its full power of two. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinQuery
open CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def seededCost (n : ℕ) := 7*n+2+(2+1+1)
theorem clockseed (n v : ℕ) (out : Word) : Does (ThinInput.seed 0) (bank n v 0 (empty out)) (seededCost n)
    (bank n v 0 (PowerCounter.frame (Padding.plain (n+2) 0 out) (n+2) 1 0)) := by
  let s:=bank n v 0 (empty out)
  let q:=s.set 0 (s.reg 0+s.reg 11)
  let t:=q.set 0 (q.reg 0+2)
  have C:=Stmt.copied s (11:Fin 13) 0 5 (by decide) (by decide) (by decide) (show s.reg 5=0 from rfl)
  have A:=added q (0:Fin 13) 2
  have I : Does (.inc 6) t 1 (t.set 6 (t.reg 6+1)) := Does.inc ..
  have eq : t.set 6 (t.reg 6+1)=bank n v 0 (PowerCounter.frame (Padding.plain (n+2) 0 out) (n+2) 1 0) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [t,q,s,bank,outer,empty,Placement.fill,layout,Padding.plain,PowerCounter.frame,
        WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  rw [eq] at I
  exact Does.seq C (Does.seq A I)

def times : ℕ→Stmt Bool 13
  | 0=>.skip
  | j+1=>(times j).seq (copyAdd 10 2 5)

theorem copies (s : Wide) (j : ℕ) (scratch : s.reg 5=0) (clean : s.reg 2=0) :
    Does (times j) s (1+j*(7*s.reg 10+2)) (s.set 2 (j*s.reg 10)) := by
  induction j with
  | zero=>
    simp only [times,Nat.zero_mul,Nat.add_zero]
    rw [show s.set 2 0=s by rw [←clean,set_self]]
    exact Does.skip s
  | succ j ih=>
    let t:=s.set 2 (j*s.reg 10)
    have next:=Stmt.copied t (10:Fin 13) 2 5 (by decide) (by decide) (by decide)
      (show t.reg 5=0 by simpa +decide [t,Store.set,update] using scratch)
    have eq : t.set 2 (t.reg 2+t.reg 10)=s.set 2 ((j+1)*s.reg 10) := by
      apply Store.extensional
      · intro i;by_cases h : i=2 <;> simp +decide [t,Store.set,update,h,Nat.succ_mul]
      · rfl
    rw [eq] at next
    simpa +decide [times,t,Store.set,update,Nat.succ_mul,Nat.add_assoc] using Does.seq ih next

def pad (k : ℕ) : Stmt Bool 13 := ((ThinInput.seed 0).seq (lift (Padding.timed k))).seq
  ((times 4).seq ((Stmt.inc 6).seq (lift ExpCounter.code)))
def padFee (n v k : ℕ) := (seededCost n+Padding.clockCost n k)+
  (1+4*(7*v+2)+(1+((10*2^(4*v)+5)*(4*v)+2+3*2^(4*v))))

theorem padding (n v k : ℕ) (out : Word) : ∃t≤padFee n v k,∃s,
    Does (pad k) (bank n v 0 (empty out)) t s ∧ s.out=out++List.replicate ((n+2)^k+2^(4*v)) false := by
  let text:=out++List.replicate ((n+2)^k) false
  let b:=Padding.plain (n+2) 0 text
  let s:=bank n v 0 b
  have initial:=Does.seq (clockseed n v out) (placed (Padding.printed_clock n 0 k out) n v 0)
  have mult:=copies s 4 rfl rfl
  let d:=s.set 2 (4*v)
  have I : Does (.inc 6) d 1 (d.set 6 (d.reg 6+1)) := Does.inc ..
  have eq : d.set 6 (d.reg 6+1)=bank n v 0 (ExpCounter.frame b (4*v) 1) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [d,s,b,bank,outer,Placement.fill,layout,Padding.plain,ExpCounter.frame,
        WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  rw [eq] at I
  obtain ⟨u,le,growth⟩:=ExpCounter.written b (4*v)
  have path:=Does.seq initial (Does.seq mult (Does.seq I (placed growth n v 0)))
  refine ⟨_,Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left le _) _) _,_,path,?_⟩
  change text++List.replicate (2^(4*v)) false=_
  simp only [text,List.replicate_add,List.append_assoc]

end Paper7.CircuitLanguages.Relativized.Counter.ThinQuery
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinQuery.padding
