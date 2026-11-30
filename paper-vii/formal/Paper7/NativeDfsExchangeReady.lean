import Paper7.NativeDfsExchangeRun

namespace Paper7.NativeDfsControl.Exchange
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl
open CircuitLanguages.Preparation.Scratch.Map
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def verdict (b:Bool):Mode:=if b then done_ else issue
theorem status (b:Bool) (x:Bits):cell (record (b::x)) 1 0=b:=by
  change cell ([true]++b::(pairs x++[false])) 1 0=b
  exact (raw_here [true] (pairs x++[false]) b).1

theorem checked (b:Bool) (x:Bits):
    let f:=atHome (record (b::x)) []
    run real (state start 0 f) 2=state (verdict b) 0 f:=by
  let f:=atHome (record (b::x)) []
  have a:=motion start inspect 0 f 2 (fun i=>f i 0) rfl
  rw [unchanged] at a
  have h:f 0 1 0=b:=status b x
  have exec:driver inspect emptyRegs (fun i=>f i 1)=some (drive (verdict b) 0 (fun i=>f i 1)):=by
    change some (drive (if f 0 1 0 then done_ else issue) 0 _)=_;rw [h];rfl
  have d:=motion inspect (verdict b) 1 f 0 _ exec
  rw [unchanged] at d
  dsimp only;change step real (step real (state start 0 f))=_
  exact (congrArg (step real) a).trans d

theorem checked_stop (b:Bool) (t:Head→ℤ→Cell):
    real.table[code (read (state (verdict b) 0 t))]=none:=by
  apply (FiniteControl.stopped (Equiv.refl Head) driver (⟨verdict b,emptyRegs,fun _=>0,t⟩:State Head 6 0)).mpr
  cases b <;>rfl

theorem all_moved (x:Bits) (b:Bool) (y:Bits):
    let z:=record (b::y)
    run real (state stamp 0 (atHome x z)) (sweepTime x z+2)=state (verdict b) 0 (atHome z []):=by
  dsimp only;rw [Sequential.run_add,swapped,checked]

theorem local_space (p:Mode) (f:Head→ℤ→Cell) (t:ℕ):Contained real (state p 0 f) t t:=by
  intro u hu i;have span:=reach real (state p 0 f) u i
  change 0-(u:ℤ)≤_ ∧ _≤0+(u:ℤ) at span;exact ⟨by omega,by omega⟩

end Paper7.NativeDfsControl.Exchange
#print axioms Paper7.NativeDfsControl.Exchange.all_moved
