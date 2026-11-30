import Paper7.GlobalParityTrialHeader
import Paper7.NativePhysicalStreamMap

/-! From the public input alone an ordinary machine computes the exact
number of fair bits required by all four nonadaptive trials. The
dyadic extension width is detected by bounded scans of true registers. -/
namespace Paper7.GlobalParityDrawBudget
open GlobalParityBinaryTower GlobalParityOrdinary GlobalParityTrialHeader NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionFixedPhysicalMap
def cap (c e:ℕ):Term 1:=((Term.constant 16).times ((budget c e (.var 0)).plus (.constant 1))).plus (.constant 1)
def plan (c e:ℕ):Plan 1:=select_ (scale_ (budget c e (.var 0)) (.var 1)) (many ((Term.constant 8).times (.var 1)) true)
theorem count (c e:ℕ) (x:Input):
    let v:=fun _:Fin 1=>x.1;let U:=(cap c e).eval v;let i:=trialLevel (c*(x.1+1)^e)
    text_ U (NativeBinary.memory (Fields.bits x)) U (plan c e) v=List.replicate (8*width i) true:=by
  let a:=x.1;let w:=c*(a+1)^e;let i:=trialLevel w;let m:=width i;let v:=fun _:Fin 1=>a
  let U:=(cap c e).eval v
  have hi:m<2*(w+1):=(widths _ (Nat.succ_pos w)).2
  have fmt:U=16*(w+1)+1:=by simp only [U,cap,Term.plus,Term.times_value,budget_,Term.eval,Bin.eval];rfl
  change text_ U _ U (plan c e) v=_
  rw [plan,selected_ _ _ _ _ _ m _ (by omega) (by intro j _;rw [GlobalParityTrialHeader.chosen,budget_];rfl)]
  apply many_ _ _ _ _ _ _ (by change 8*m≤U;omega)
theorem measured (c e:ℕ):Computed (fun x:Input=>x) (fun x=>Fields.word (List.replicate (8*width (trialLevel (c*(x.1+1)^e))) true)):=by
  obtain ⟨D,o,f,C,d,run_,out⟩:=CircuitBlocks.Boundary.Emit.plain_plan .empty (plan c e) (cap c e) (cap c e)
  apply from_total _ _ D o f C d run_;intro x
  rw [←Fields.word_bits (f x)];apply congrArg Fields.word
  have pos:0<(cap c e).eval (fun _:Fin 1=>x.1):=Nat.succ_pos _
  exact (out x pos).trans (count c e x)
#print axioms measured
end Paper7.GlobalParityDrawBudget
