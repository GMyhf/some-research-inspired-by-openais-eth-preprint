import Paper7.NativeArithmeticTransposeBody
import Paper7.NativeArithmeticTransposeInputCount
import Paper7.WordMultiTapeCounterPairedBounds
import Paper7.WordMultiTapeCounterRawStream

namespace Paper7.NativeArithmeticFile.Transpose
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Call NativeBoolean

def liftStore (s : Store Bool 10):=pack s.reg (emptyStore (h:=workSize) s.out)
def measure (x : Symbol):=outer (measureSmall x)

theorem lift_pass {s t : Store Bool 10} {xs : List Symbol} (h : Fold.Pass measureSmall s xs u t) :
    Fold.Pass measure (liftStore s) xs u (liftStore t):=by
  induction h with | nil=>exact .nil _ | cons one _ ih=>exact .cons (parent_run workSize one) ih

theorem measure_banked (D : Description) :
    Fold.Bounded measure 64 (bank (measuring 0 0 0 0 0) []) D.write (bank (measuring (D.inputs+1) D.precision D.body.length 1 1) []):=by
  obtain ⟨u,hu,p⟩:=measured D
  exact ⟨u,hu,lift_pass p⟩

def wholeSize:=registers+2+1
def firstPass : Symbol→Stmt Bool wholeSize:=Fold.Product.combine measure InputCount.handler
def silent (_ : Symbol) : Stmt Bool 2:=.skip
def secondPass : Symbol→Stmt Bool wholeSize:=Fold.Product.combine generate silent
def served (D : Description):=NativeArithmeticFile.file (18*(D.inputs+1)+D.body.length) (absolute D.precision (18*(D.inputs+1)) D.body)
def handoff (D : Description) : Store Bool wholeSize:=Fold.Product.bank (bank (measuring (D.inputs+1) D.precision D.body.length 1 1) []) (InputCount.store D.inputs 1) []
def finalData (D : Description):=state (18*(D.inputs+1)) D.precision D.body.length D.body.length 0 0 0 0 0
def resultStore (D : Description) : Store Bool wholeSize:=Fold.Product.bank (bank (finalData D) (served D)) (InputCount.store D.inputs 1) (served D)

theorem silent_pass (s : Store Bool 2) (xs : List Symbol) : Fold.Bounded silent 2 s xs s:=by
  induction xs with | nil=>exact Fold.empty_pass .. | cons x xs ih=>exact (Fold.single_pass (f:=silent) (x:=x) (Does.skip s) le_rfl).append ih

theorem starting : Fold.Product.bank (bank (measuring 0 0 0 0 0) []) (InputCount.store 0 0) []=Fold.Replay.zero Bool wholeSize:=by
  have first_ : vals (measuring 0 0 0 0 0)=fun _=>0:=by funext i;fin_cases i <;> rfl
  have second_ : (InputCount.store 0 0).reg=fun _=>0:=by funext i;fin_cases i <;> rfl
  have inner : bank (measuring 0 0 0 0 0) []=Fold.Replay.zero Bool registers:=by unfold bank;rw [first_];exact all_zero 10 workSize []
  rw [inner]
  change pack (fun _ : Fin registers=>0) (⟨(InputCount.store 0 0).reg,[]⟩:Store Bool 2)=_
  rw [second_];exact all_zero registers 2 []

theorem passes (D : Description) :
    Fold.Bounded firstPass 67 (Fold.Replay.zero Bool wholeSize) D.write (handoff D) ∧
    Fold.Bounded secondPass (budget (radius D)+2) (handoff D) D.write (resultStore D):=by
  have h:=Fold.Product.bound_right (measure_banked D) (InputCount.first D) rfl
  change Fold.Bounded firstPass 67 (Fold.Product.bank (bank (measuring 0 0 0 0 0) []) (InputCount.store 0 0) []) D.write (handoff D) at h
  rw [starting] at h
  exact ⟨h,Fold.Product.bound_right (full_replay D) (silent_pass (InputCount.store D.inputs 1) D.write) rfl⟩

end Paper7.NativeArithmeticFile.Transpose
#print axioms Paper7.NativeArithmeticFile.Transpose.passes
