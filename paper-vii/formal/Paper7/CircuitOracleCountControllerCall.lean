import Paper7.CircuitOracleCountController
import Paper7.CircuitOracleCountClockReady

/-! Physically invoke a prepared address at a changing iteration.
The elapsed-clock invariant is taken from this very original-input
execution, so the oracle sees exactly the entire submitted tape. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CountController
open Streams

def P (I W : Piece r) (j : Fin r) := code I.code W.code j
def M (I W : Piece r) (j : Fin r) := Streams.machine (P I W j)

theorem invoked (I W : Piece r) (j : Fin r) (pure : Local W.code) (x : ReductionLanguages.Input) (A : Word→Bool)
    (d : Data r) (empty : d.word=[]) (q out : Word) (B e : ℕ)
    (wrote : Runs W x A d {d with word:=q} B)
    (reach : (M I W j).execute A 0 ((M I W j).initial x) e=active x (d.atPC (right I.phases W.code.first)) out) :
    ∃v≤B+(q.length+2),(M I W j).execute A e (active x (d.atPC (right I.phases W.code.first)) out) v=
      active x (d.atPC (test I.phases W.phases)) (A q::out) := by
  let F := P I W j
  let R := M I W j
  let end_ : Data r := {d with word:=q}
  obtain ⟨i,halt,t,fee,physical_⟩ := fragment (dest:=F) (right I.phases) pure
    (fun z sn u h=>by apply (write_op I.code W.code j z sn).trans;rw [h];rfl) x A d end_ B wrote out e
  let s := end_.atPC (right I.phases i)
  have first : R.execute A 0 (R.initial x) (e+t)=active x s out := by
    rw [Machine.execute_add,reach,Nat.zero_add];exact physical_
  have room := within F x A (e+t) s out first
  have call : F.fetch s.pc (snapshot x s)=.ask (test I.phases W.phases) (test I.phases W.phases) := by
    change (code ..).fetch (right I.phases i) _=_
    rw [write_op]
    change routed _ _ (W.code.fetch i (snapshot x (end_.atPC i)))=_
    rw [halt];rfl
  have run := Streams.submitted F x s out A (e+t) room _ _ call
  refine ⟨t+(q.length+2),by omega,?_⟩
  rw [Machine.execute_add]
  apply (congrArg (fun C=>R.execute A (e+t) C (q.length+2)) physical_).trans
  have same : s.reversed=q.reverse := rfl
  simp only [same,List.length_reverse,List.reverse_reverse,ite_self] at run
  have restored : (⟨test I.phases W.phases,s.input,s.counter,[]⟩:State r _)=d.atPC (test I.phases W.phases) := by
    simp [Data.atPC,empty,s,end_]
  exact run.trans (congrArg (fun z=>active x z (A q::out)) restored)

end Paper7.CircuitLanguages.Relativized.Counter.CountController
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountController.invoked
