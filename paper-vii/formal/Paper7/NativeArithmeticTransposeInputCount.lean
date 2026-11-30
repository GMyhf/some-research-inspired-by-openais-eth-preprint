import Paper7.NativeArithmeticTransposeMeasure

/-! A disjoint pair of counter heads retains the original input count
for the succeeding evaluator. Only ticks before the first divider
advance the size head. -/
namespace Paper7.NativeArithmeticFile.Transpose.InputCount
open WordSimulation WordSimulation.MultiTape CounterCode Stmt NativeBoolean

def handler : Symbol→Stmt Bool 2
  | .tick=>.cond 1 (.inc 0) .skip | .divider=>.cond 1 (.inc 1) .skip | _=>.skip
def store (n flag : ℕ) : Store Bool 2:=⟨![n,flag],[]⟩

theorem move (n flag : ℕ) : (store n flag).set 0 (n+1)=store (n+1) flag:=by
  apply Store.extensional;· intro i;fin_cases i <;> simp [Store.set,store,update]
  · rfl
theorem mark (n : ℕ) : (store n 0).set 1 1=store n 1:=by
  apply Store.extensional;· intro i;fin_cases i <;> simp [Store.set,store,update]
  · rfl
theorem ticks (n m : ℕ) : Fold.Bounded handler 3 (store n 0) (List.replicate m .tick) (store (n+m) 0):=by
  induction m generalizing n with
  | zero=>exact Fold.empty_pass ..
  | succ m ih=>
    have one : Does (handler .tick) (store n 0) 2 (store (n+1) 0):=by
      apply Does.yes (s:=store n 0) (i:=1) (n:=1) rfl
      rw [←move]
      exact Does.inc .. 
    have both:=(Fold.single_pass (f:=handler) (x:=.tick) one le_rfl).append (ih (n+1))
    simpa only [List.replicate_succ,List.singleton_append,show n+1+m=n+(m+1) from by omega] using both

theorem suffix (xs : List Symbol) (n : ℕ) : Fold.Bounded handler 3 (store n 1) xs (store n 1):=by
  induction xs with
  | nil=>exact Fold.empty_pass ..
  | cons x xs ih=>
    have one : Fold.Bounded handler 3 (store n 1) [x] (store n 1):=by
      cases x with
      | tick|divider=>exact Fold.single_pass (f:=handler) (Does.no (show (store n 1).reg 1≠0 from Nat.one_ne_zero) (Does.skip _)) le_rfl
      | literal _|finish _|blank=>exact Fold.single_pass (Does.skip _) (by decide)
    exact one.append ih

theorem first (D : Description) : Fold.Bounded handler 3 (store 0 0) D.write (store D.inputs 1):=by
  have hit:=ticks 0 D.inputs
  rw [Nat.zero_add] at hit
  have set_ : Does (handler .divider) (store D.inputs 0) 2 (store D.inputs 1):=by
    apply Does.yes (s:=store D.inputs 0) (i:=1) (n:=1) rfl
    rw [←mark];exact Does.inc ..
  have whole:=((hit.append (Fold.single_pass set_ le_rfl)).append (suffix (numeral D.precision++NativeBoolean.file D.body) D.inputs))
  simpa only [Description.write,numeral,List.append_assoc] using whole

end Paper7.NativeArithmeticFile.Transpose.InputCount
#print axioms Paper7.NativeArithmeticFile.Transpose.InputCount.first
