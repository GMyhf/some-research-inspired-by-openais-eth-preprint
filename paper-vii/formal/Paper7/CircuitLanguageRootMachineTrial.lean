import Paper7.CircuitOracleCountBank
import Paper7.CircuitOracleCountSeed

/-! Test the next integer candidate for the original minimal padding
root. Its fixed power is multiplied on physical registers, then its
units are subtracted from the measured original input length. -/
namespace Paper7.CircuitLanguages.Preparation.RootMachine
open Relativized Counter CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def consume : Stmt Bool 13 := .loop 6 (.seq (.dec 6) (.dec 12))

theorem consumed (s : Wide) : Does consume s (3*s.reg 6+1)
    ((s.set 6 0).set 12 (s.reg 12-s.reg 6)) := by
  let path := fun j=>(s.set 6 j).set 12 (s.reg 12-(s.reg 6-j))
  have pick (i : ℕ) : (path i).reg 6=i := by simp +decide [path,Store.set,update]
  have next (j : ℕ) (lt : j<s.reg 6) : Does (.seq (.dec 6) (.dec 12)) (path (j+1)) 2 (path j) := by
    let a := path (j+1)
    let b := a.set 6 (a.reg 6-1)
    have D : Does (.dec 6) a 1 b := Does.dec ..
    have E : Does (.dec 12) b 1 (b.set 12 (b.reg 12-1)) := Does.dec ..
    have last : b.set 12 (b.reg 12-1)=path j := by
      apply Store.extensional
      · intro i;fin_cases i <;> simp +decide [a,b,path,Store.set,update];omega
      · rfl
    rw [last] at E
    exact Does.seq D E
  have run := countdown (6:Fin 13) (.seq (.dec 6) (.dec 12)) path (s.reg 6) 2 (fun i _=>pick i) next
  have init : path (s.reg 6)=s := by simp [path,set_self]
  rw [init] at run
  simpa [consume,path] using run

def state (n d k : ℕ) := bank n d (n-d^(k+1)) (empty [])
def seed : Stmt Bool 13 := .seq (clear 12) (.seq (.inc 10) (.seq (copyAdd 10 0 5) (.inc 6)))
def body (k : ℕ) : Stmt Bool 13 := .seq seed (.seq (lift (PowerCounter.raised (k+1)))
  (.seq (copyAdd 11 12 5) (.seq consume (clear 0))))
def single (n d k : ℕ) := let u := d+1
  ((2*(n-d^(k+1))+1)+(1+((7*u+2)+1)))+(PowerCounter.clock u (k+1)+((7*n+2)+((3*u^(k+1)+1)+(2*u+1))))

theorem trial (n d k : ℕ) : Does (body k) (state n d k) (single n d k) (state n (d+1) k) := by
  let a := state n d k
  let b := a.set 12 0
  let c := b.set 10 (b.reg 10+1)
  let e := c.set 0 (c.reg 0+c.reg 10)
  have A := cleared a (12:Fin 13)
  have B : Does (.inc 10) b 1 c := Does.inc ..
  have C := copied c (10:Fin 13) 0 5 (by decide) (by decide) (by decide) (show c.reg 5=0 from rfl)
  have E : Does (.inc 6) e 1 (e.set 6 (e.reg 6+1)) := Does.inc ..
  let base := empty []
  have init : e.set 6 (e.reg 6+1)=bank n (d+1) 0 (PowerCounter.frame base (d+1) 1 0) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [a,b,c,e,state,bank,Placement.fill,layout,outer,
        WordSimulation.MultiTape.Placement.Layout.prefix,PowerCounter.frame,base,empty,Store.set,update]
    · rfl
  rw [init] at E
  have P := placed (PowerCounter.powered base (d+1) (k+1)) n (d+1) 0
  let z := bank n (d+1) 0 (PowerCounter.frame base (d+1) ((d+1)^(k+1)) 0)
  let t := z.set 12 (z.reg 12+z.reg 11)
  let f := (t.set 6 0).set 12 (t.reg 12-t.reg 6)
  have F := copied z (11:Fin 13) 12 5 (by decide) (by decide) (by decide) (show z.reg 5=0 from rfl)
  have G := consumed t
  have H := cleared f (0:Fin 13)
  have last : f.set 0 0=state n (d+1) k := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [state,f,t,z,base,bank,Placement.fill,layout,outer,
        WordSimulation.MultiTape.Placement.Layout.prefix,PowerCounter.frame,empty,Store.set,update]
    · rfl
  rw [last] at H
  exact Does.seq (Does.seq A (Does.seq B (Does.seq C E))) (Does.seq P (Does.seq F (Does.seq G H)))

end Paper7.CircuitLanguages.Preparation.RootMachine
#print axioms Paper7.CircuitLanguages.Preparation.RootMachine.trial
