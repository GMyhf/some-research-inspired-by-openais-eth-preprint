import Paper7.NativeArithmeticTransposeDispatch

namespace Paper7.NativeArithmeticFile.Transpose
open WordSimulation WordSimulation.MultiTape CounterCode Stmt NativeBoolean

theorem ticks_first (B w G i x y n N : ℕ) (os : List Bool) :
    Fold.Bounded generate (budget N) (bank (state B w G i x y 0 0 0) os) (List.replicate n .tick)
      (bank (state B w G i (x+n) y 0 0 0) os):=by
  induction n generalizing x with
  | zero=>exact Fold.empty_pass ..
  | succ n ih=>
    let r:=state B w G i x y 0 0 0
    have work : Does (generate .tick) (bank r os) (1+(1+(1+3))) (bank (state B w G i (x+1) y 0 0 0) os):=
      Does.yes (by rw [key_value];rfl) (Does.yes (by rw [key_value];rfl)
        (Does.yes (by rw [key_value];rfl) (outside_run (update_run [.add .left 1] r os))))
    have one:=Fold.single_pass (f:=generate) (x:=.tick) work ((by omega : 1+(1+(1+3))+1≤6*N+24).trans (budget_large N))
    have all_:=one.append (ih (x+1))
    simpa only [List.replicate_succ,List.singleton_append,show x+1+n=x+(n+1) from by omega] using all_

theorem ticks_second (B w G i x y n N : ℕ) (os : List Bool) :
    Fold.Bounded generate (budget N) (bank (state B w G i x y 0 0 1) os) (List.replicate n .tick)
      (bank (state B w G i x (y+n) 0 0 1) os):=by
  induction n generalizing y with
  | zero=>exact Fold.empty_pass ..
  | succ n ih=>
    let r:=state B w G i x y 0 0 1
    have work : Does (generate .tick) (bank r os) (1+(1+(1+3))) (bank (state B w G i x (y+1) 0 0 1) os):=
      Does.yes (by rw [key_value];rfl) (Does.yes (by rw [key_value];rfl)
        (Does.no (by rw [key_value];change 1≠0;decide) (outside_run (update_run [.add .right 1] r os))))
    have one:=Fold.single_pass (f:=generate) (x:=.tick) work ((by omega : 1+(1+(1+3))+1≤6*N+24).trans (budget_large N))
    have all_:=one.append (ih (y+1))
    simpa only [List.replicate_succ,List.singleton_append,show y+1+n=y+(n+1) from by omega] using all_

theorem divider_body (B w G i x N : ℕ) (os : List Bool) :
    Fold.Bounded generate (budget N) (bank (state B w G i x 0 0 0 0) os) [.divider]
      (bank (state B w G i x 0 0 0 1) os):=by
  let r:=state B w G i x 0 0 0 0
  have work : Does (generate .divider) (bank r os) (1+(1+3)) (bank (state B w G i x 0 0 0 1) os):=
    Does.yes (by rw [key_value];rfl) (Does.yes (by rw [key_value];rfl) (outside_run (update_run [.add .operand 1] r os)))
  exact Fold.single_pass work ((by omega : 1+(1+3)+1≤6*N+24).trans (budget_large N))

theorem headers_run (B w G n N : ℕ) (os : List Bool) :
    Fold.Bounded generate (budget N) (bank (state B w G 0 0 0 1 1 0) os) (numeral n++numeral w)
      (bank (state B w G 0 0 0 0 0 0) os):=by
  let a:=state B w G 0 0 0 1 1 0
  let b:=state B w G 0 0 0 0 1 0
  let c:=state B w G 0 0 0 0 0 0
  have one : Does (generate .tick) (bank a os) (1+1) (bank a os):=Does.no (by rw [key_value];change 1≠0;decide) (.skip _)
  have two : Does (generate .divider) (bank a os) (1+4) (bank b os):=Does.no (by rw [key_value];change 1≠0;decide) (outside_run (update_run [.clear .first] a os))
  have three : Does (generate .tick) (bank b os) (1+(1+1)) (bank b os):=Does.yes (by rw [key_value];rfl) (Does.no (by rw [key_value];change 1≠0;decide) (.skip _))
  have four : Does (generate .divider) (bank b os) (1+(1+4)) (bank c os):=Does.yes (by rw [key_value];rfl) (Does.no (by rw [key_value];change 1≠0;decide) (outside_run (update_run [.clear .second] b os)))
  have fee_:=budget_large N
  have hd:=(Fold.single_pass one (K:=budget N) (by omega)).repeat_same n
  have wd:=(Fold.single_pass three (K:=budget N) (by omega)).repeat_same w
  exact (hd.append (Fold.single_pass two (by omega))).append (wd.append (Fold.single_pass four (by omega)))

end Paper7.NativeArithmeticFile.Transpose
#print axioms Paper7.NativeArithmeticFile.Transpose.headers_run
