import Paper7.GlobalParityGateBlocks
import Paper7.GlobalParityReverseBlocks

/-! Exact-one traverses the same incidence list backwards. Only the
first visited edge uses the initial register distance one. The next four
truth rows reproduce the original shared two-register update. -/
namespace Paper7.GlobalParityMatchingSchedule
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityGateBlocks GlobalParityTruthRecords GlobalParityMatchingRecords
def item (z:ℕ×ℕ):=step (if z.1=0 then 1 else 3) z.2
theorem source_ (is_:List ℕ):ones is_=[.constant true,.constant false]++(tag (fun _=>1) 0 is_.reverse).flatMap item:=by
  induction is_ with
  | nil=>rfl
  | cons a l ih=>
    rw [ones,ih,List.reverse_cons,GlobalParityWeightedPositions.joined,List.flatMap_append]
    have fee:charge (fun _:ℕ=>1) l.reverse=l.length:=by simp [charge]
    rw [fee,Nat.zero_add,tag,tag,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    congr 1;apply congrArg (fun r=>(tag (fun _=>1) 0 l.reverse).flatMap item++r)
    cases l <;>rfl
def termVal {k:ℕ} (a:Term k) (v:Fin k→ℕ):=a.eval v
def tmv {k m:ℕ} (r:Fin k→Fin m) (a:Term k):=a.rename r
def oneFee {k:ℕ} (_:Term k):Printer Unit k:=letter ()
def eachStep (a i:Term k):Code k:=lines [.input i,.bin (fun p q=>p && !q) (a.plus (.constant 1)) (.constant 0),
    .bin (fun p q=>p && !q) (.constant 2) (.constant 1),.bin (· && ·) (a.plus (.constant 3)) (.constant 2),
    .bin (· || ·) (.constant 1) (.constant 0)]
theorem each_correct (a i:Term k) (v:Fin k→ℕ):(eachStep a i).denote val_ v=step (a.eval v) (i.eval v):=by rw [eachStep,rows];rfl
def emitStep {k:ℕ} (x:Term k×Term k):Code k:=.test x.1 (.constant 0) (eachStep (.constant 1) x.2) (eachStep (.constant 3) x.2)
theorem step_ (x:Term k×Term k) (v:Fin k→ℕ):
    (emitStep x).denote val_ v=item (GlobalParityLocatedBlocks.valued termVal x v):=by
  rw [emitStep,Blocks.denote];change (if x.1.eval v≤0 then _ else _)=step (if x.1.eval v=0 then 1 else 3) (x.2.eval v)
  by_cases h:x.1.eval v=0
  · rw [if_pos (by omega),if_pos h];exact each_correct ..
  · rw [if_neg (by omega),if_neg h];exact each_correct .. 
def check (p:Blocks Term d):Code d:=.append (lines [.constant true,.constant false])
  ((locate tmv oneFee (GlobalParityReverseBlocks.backward tmv p id) id (.constant 0)).bind emitStep)
theorem original (p:Blocks Term d) (v:Fin d→ℕ):(check p).denote val_ v=ones (p.denote termVal v):=by
  let R:=GlobalParityReverseBlocks.backward tmv p id
  let L:=locate tmv oneFee R id (.constant 0)
  have mv:∀{k m} (r:Fin k→Fin m) (a:Term k) (w:Fin m→ℕ),termVal (tmv r a) w=termVal a (w∘r):=fun r a w=>Term.renamed a r w
  have back_:R.denote termVal v=(p.denote termVal v).reverse:=GlobalParityReverseBlocks.exact_ tmv termVal mv p id v
  have ids:L.denote (GlobalParityLocatedBlocks.valued termVal) v=tag (fun _=>1) 0 (R.denote termVal v):=
    GlobalParityLocatedBlocks.correct termVal tmv oneFee (fun _=>1) mv (fun _ _=>rfl) R id (.constant 0) v
  change [Row.constant true,Row.constant false]++(L.bind emitStep).denote val_ v=_
  rw [Blocks.bound (GlobalParityLocatedBlocks.valued termVal) val_ emitStep item step_,ids,back_,source_]
#print axioms original
end Paper7.GlobalParityMatchingSchedule

