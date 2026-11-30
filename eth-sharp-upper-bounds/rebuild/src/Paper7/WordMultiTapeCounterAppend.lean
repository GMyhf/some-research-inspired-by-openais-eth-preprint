import Paper7.WordMultiTapeCounterFoldCost

/-! A counter program appends to its stream and never reads already
emitted bytes. A verified multi-token pass therefore also works after
an arbitrary earlier physical output prefix. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt

def withPrefix (xs : List Z) (s : Store Z k) : Store Z k:={s with out:=xs++s.out}

theorem Does.withPrefix {c : Stmt Z k} {s t : Store Z k} (ran : Does c s n t) (xs : List Z) :
    Does c (Stmt.withPrefix xs s) n (Stmt.withPrefix xs t) := by
  induction ran with
  | skip=>exact Does.skip _
  | inc=>exact Does.inc .. 
  | dec=>exact Does.dec .. 
  | emit s x=>
    have e:=Does.emit (Stmt.withPrefix xs s) x
    simpa only [Stmt.withPrefix,List.append_assoc] using e
  | seq _ _ a b=>exact Does.seq a b
  | yes cond _ a=>exact Does.yes cond a
  | no cond _ a=>exact Does.no cond a
  | stop cond=>exact Does.stop cond
  | again cond _ _ a b=>exact Does.again cond a b

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold
open Stmt

theorem Pass.withPrefix {f : X→Stmt Z k} (h : Pass f s xs n t) (out : List Z) :
    Pass f (Stmt.withPrefix out s) xs n (Stmt.withPrefix out t):=by
  induction h with | nil=>exact Pass.nil _ | cons op _ ih=>exact Pass.cons (op.withPrefix out) ih

end Paper7.WordSimulation.MultiTape.CounterCode.Fold
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.Pass.withPrefix
