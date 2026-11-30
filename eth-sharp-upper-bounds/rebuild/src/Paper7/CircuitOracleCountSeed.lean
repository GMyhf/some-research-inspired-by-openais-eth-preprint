import Paper7.CircuitOracleCountBank
import Paper7.CircuitOracleCounterPadding

/-! Transfer the measured original length, the fixed label length and
the dynamic numeric-field width into the actual padding register bank.
The original input-length and loop-index registers remain available. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CountBank
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def add (i : Fin r) : ℕ→Stmt Bool r
  | 0=>.skip
  | v+1=>.seq (add i v) (.inc i)

theorem added (s : Store Bool r) (i : Fin r) (v : ℕ) : Does (add i v) s (v+1) (s.set i (s.reg i+v)) := by
  induction v with
  | zero=>simpa [add,set_self] using Does.skip s
  | succ v ih=>
    let t := s.set i (s.reg i+v)
    have I : Does (.inc i) t 1 (t.set i (t.reg i+1)) := Does.inc ..
    have end_ : t.set i (t.reg i+1)=s.set i (s.reg i+(v+1)) := by
      apply Store.extensional
      · intro j;by_cases eq : j=i <;> simp [eq,t,Store.set,update,Nat.add_assoc]
      · rfl
    rw [end_] at I
    exact Does.seq ih I

def seed (m : ℕ) : Stmt Bool 13 := .seq (clear 6) (.seq (copyAdd 11 0 5) (.seq (copyAdd 11 1 5)
  (.seq (copyAdd 7 1 5) (.seq (move 7 1) (.seq (add 0 2) (.seq (add 1 (m+1)) (.inc 6)))))))

def payloadLen (n m B : ℕ) := (n+B+B)+(m+1)
def seedCost (n j m B : ℕ) := (2*j+1)+((7*n+2)+((7*n+2)+((7*B+2)+((3*B+1)+(3+((m+2)+1))))))

theorem seeded (n j m B : ℕ) (out : Word) :
    Does (seed m) (bank n j 0 (temp j B out)) (seedCost n j m B)
      (bank n j 0 (PowerCounter.frame (Padding.plain (n+2) (payloadLen n m B) out) (n+2) 1 0)) := by
  let a := bank n j 0 (temp j B out)
  let b := a.set 6 0
  let c := b.set 0 (b.reg 0+b.reg 11)
  let d := c.set 1 (c.reg 1+c.reg 11)
  let e := d.set 1 (d.reg 1+d.reg 7)
  let f := (e.set 7 0).set 1 (e.reg 1+e.reg 7)
  let g := f.set 0 (f.reg 0+2)
  let h := g.set 1 (g.reg 1+(m+1))
  have A := cleared a (6:Fin 13)
  have B_ := copied b (11:Fin 13) 0 5 (by decide) (by decide) (by decide) (show b.reg 5=0 from rfl)
  have C := copied c (11:Fin 13) 1 5 (by decide) (by decide) (by decide) (show c.reg 5=0 from rfl)
  have D := copied d (7:Fin 13) 1 5 (by decide) (by decide) (by decide) (show d.reg 5=0 from rfl)
  have E := Stmt.moved e (7:Fin 13) 1 (by decide)
  have F := added f (0:Fin 13) 2
  have G := added g (1:Fin 13) (m+1)
  have H : Does (.inc 6) h 1 (h.set 6 (h.reg 6+1)) := Does.inc ..
  have last : h.set 6 (h.reg 6+1)=bank n j 0 (PowerCounter.frame (Padding.plain (n+2) (payloadLen n m B) out) (n+2) 1 0) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [a,b,c,d,e,f,g,h,bank,outer,Placement.fill,layout,
        WordSimulation.MultiTape.Placement.Layout.prefix,temp,Store.set,update,PowerCounter.frame,Padding.plain,payloadLen]
    · rfl
  rw [last] at H
  exact Does.seq A (Does.seq B_ (Does.seq C (Does.seq D (Does.seq E (Does.seq F (Does.seq G H))))))

end Paper7.CircuitLanguages.Relativized.Counter.CountBank
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountBank.seeded
