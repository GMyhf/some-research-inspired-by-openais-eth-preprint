import Paper7.NativeArithmeticTransposeControl
import Paper7.WordMultiTapeCounterFoldCost

/-! One complete scan costs at most 64 transitions per source symbol.
The counted numerals and operation terminators are precisely the
headers and rows of the original reverse-reference package. -/
namespace Paper7.NativeArithmeticFile.Transpose
open WordSimulation WordSimulation.MultiTape CounterCode Stmt NativeBoolean

def count (r : Regs) : Symbol→Regs
  | .tick=>if r.first=0 then after r block else if r.second=0 then after r [.add .width 1] else r
  | .divider=>if r.first=0 then after r (block++[.add .first 1]) else if r.second=0 then after r [.add .second 1] else r
  | .literal _ | .finish _=>after r finished
  | .blank=>r

theorem count_one (s : Symbol) (r : Regs) : Fold.Bounded measureSmall 64 (core r []) [s] (core (count r s) []):=by
  cases s with
  | tick=>
    by_cases f:r.first=0
    · rw [count,if_pos f]
      apply Fold.single_pass (f:=measureSmall) (x:=.tick) (Does.yes (i:=Key.first.slot) (show (core r []).reg _=0 from f) (update_run _ r []))
      norm_num [fee,block,Change.steps]
    · rw [count,if_neg f]
      by_cases g:r.second=0
      · rw [if_pos g]
        apply Fold.single_pass (f:=measureSmall) (x:=.tick) (Does.no (i:=Key.first.slot) (show (core r []).reg _≠0 from f)
          (Does.yes (i:=Key.second.slot) (show (core r []).reg _=0 from g) (update_run _ r [])))
        norm_num [fee,block,Change.steps]
      · rw [if_neg g]
        exact Fold.single_pass (f:=measureSmall) (x:=.tick) (Does.no (i:=Key.first.slot) f (Does.no (i:=Key.second.slot) g (Does.skip _))) (by decide)
  | divider=>
    by_cases f:r.first=0
    · rw [count,if_pos f]
      apply Fold.single_pass (f:=measureSmall) (x:=.divider) (Does.yes (i:=Key.first.slot) (show (core r []).reg _=0 from f) (update_run _ r []))
      norm_num [fee,block,Change.steps]
    · rw [count,if_neg f]
      by_cases g:r.second=0
      · rw [if_pos g]
        apply Fold.single_pass (f:=measureSmall) (x:=.divider) (Does.no (i:=Key.first.slot) (show (core r []).reg _≠0 from f)
          (Does.yes (i:=Key.second.slot) (show (core r []).reg _=0 from g) (update_run _ r [])))
        norm_num [fee,block,Change.steps]
      · rw [if_neg g]
        exact Fold.single_pass (f:=measureSmall) (x:=.divider) (Does.no (i:=Key.first.slot) f (Does.no (i:=Key.second.slot) g (Does.skip _))) (by decide)
  | literal b | finish b=>exact Fold.single_pass (update_run finished r []) (by norm_num [fee,finished,Change.steps])
  | blank=>exact Fold.single_pass (Does.skip _) (by decide)

def counted (r : Regs) : List Symbol→Regs | []=>r | s::ss=>counted (count r s) ss
theorem count_all (xs : List Symbol) (r : Regs) :
    Fold.Bounded measureSmall 64 (core r []) xs (core (counted r xs) []):=by
  induction xs generalizing r with
  | nil=>exact Fold.empty_pass .. 
  | cons s xs ih=>exact (count_one s r).append (ih (count r s))

theorem counted_append (r : Regs) (xs ys : List Symbol) : counted r (xs++ys)=counted (counted r xs) ys:=by
  induction xs generalizing r with | nil=>rfl | cons x xs ih=>exact ih _

theorem tick_block (n m : ℕ) :
    counted (measuring n 0 0 0 0) (List.replicate m .tick)=measuring (n+m) 0 0 0 0:=by
  induction m generalizing n with
  | zero=>rfl
  | succ m ih=>
    rw [List.replicate_succ,counted]
    have eq : count (measuring n 0 0 0 0) .tick=measuring (n+1) 0 0 0 0:=by simp [count,block,after,Change.act,Key.get,Key.put,measuring,Nat.mul_succ]
    simpa only [eq,show n+1+m=n+(m+1) from by omega] using ih (n+1)

theorem tick_width (n w m : ℕ) :
    counted (measuring n w 0 1 0) (List.replicate m .tick)=measuring n (w+m) 0 1 0:=by
  induction m generalizing w with
  | zero=>rfl
  | succ m ih=>
    rw [List.replicate_succ,counted]
    change counted (measuring n (w+1) 0 1 0) _=_
    simpa only [show w+1+m=w+(m+1) from by omega] using ih (w+1)

theorem both_headers (n w : ℕ) :
    counted (measuring 0 0 0 0 0) (numeral n++numeral w)=measuring (n+1) w 0 1 1:=by
  simp only [numeral,counted_append,tick_block,Nat.zero_add,counted]
  have sep : count (measuring n 0 0 0 0) .divider=measuring (n+1) 0 0 1 0:=by
    simp [count,block,after,Change.act,Key.get,Key.put,measuring,Nat.mul_succ]
  rw [sep,tick_width,Nat.zero_add]
  rfl

theorem skip_ticks (n w g m : ℕ) :
    counted (measuring n w g 1 1) (List.replicate m .tick)=measuring n w g 1 1:=by
  induction m with | zero=>rfl | succ m ih=>rw [List.replicate_succ];exact ih

theorem count_record (n w g : ℕ) (p : Op) :
    counted (measuring n w g 1 1) (NativeBoolean.record p)=measuring n w (g+1) 1 1:=by
  cases p with
  | constant b=>simp [NativeBoolean.record,counted,count,finished,after,Change.act,Key.get,Key.put,measuring,Nat.add_assoc]
  | add x y | sub x y | mul x y=>
    simp only [NativeBoolean.record,binaryRecord,counted_append,skip_ticks,counted]
    change count (counted (measuring n w g 1 1) (List.replicate y .tick)) _=_
    rw [skip_ticks]
    simp [count,finished,after,Change.act,Key.get,Key.put,measuring,Nat.add_assoc]

theorem count_body (ps : List Op) (n w g : ℕ) :
    counted (measuring n w g 1 1) (NativeBoolean.file ps)=measuring n w (g+ps.length) 1 1:=by
  induction ps generalizing g with
  | nil=>rfl
  | cons p ps ih=>
    change counted _ (NativeBoolean.record p++NativeBoolean.file ps)=_
    rw [counted_append,count_record,ih]
    congr 1;simp only [List.length_cons];omega

theorem measured (D : Description) :
    Fold.Bounded measureSmall 64 (core (measuring 0 0 0 0 0) []) D.write (core (measuring (D.inputs+1) D.precision D.body.length 1 1) []):=by
  have run_:=count_all D.write (measuring 0 0 0 0 0)
  rw [Description.write,counted_append _ (numeral D.inputs++numeral D.precision),both_headers,count_body,Nat.zero_add] at run_
  exact run_

end Paper7.NativeArithmeticFile.Transpose
#print axioms Paper7.NativeArithmeticFile.Transpose.measured
