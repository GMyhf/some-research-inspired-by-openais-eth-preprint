import Paper7.GlobalParityLocatedBlocks
import Paper7.GlobalParityClockSchedule

/-! Symbolic instructions in the original shared verifier use public
integer counters for input numbers and both backward references. -/
namespace Paper7.GlobalParityGateBlocks
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityTruthRecords GlobalParityPublicBlocks
open GlobalParityWeightedPositions
inductive Inst (k:ℕ) where
  | input (address:Term k)
  | constant (b:Bool)
  | bin (f:Bool→Bool→Bool) (a b:Term k)
def val_ {k:ℕ} (i:Inst k) (v:Fin k→ℕ):Row ℕ:=match i with
  | .input a=>.input (a.eval v)
  | .constant b=>.constant b
  | .bin f a b=>.binary f (a.eval v) (b.eval v)
def move_ {k m:ℕ} (f:Fin k→Fin m):Inst k→Inst m
  | .input a=>.input (a.rename f)
  | .constant b=>.constant b
  | .bin p a b=>.bin p (a.rename f) (b.rename f)
theorem moved (f:Fin k→Fin m) (a:Inst k) (v:Fin m→ℕ):val_ (move_ f a) v=val_ a (v∘f):=by
  cases a <;>simp [val_,move_,Term.renamed]
def cost {k:ℕ} (_:Inst k):Printer Unit k:=letter ()
theorem charged (a:Inst k) (v:Fin k→ℕ):(cost a).text v=List.replicate 1 ():=rfl
abbrev Code:=Blocks Inst
def line (a:Inst k):Code k:=.one a
def lines (s:List (Inst k)):Code k:=s.foldr (fun i tail=>.append (line i) tail) .empty
theorem rows (s:List (Inst k)) (v:Fin k→ℕ):(lines s).denote val_ v=s.map (val_ · v):=by
  induction s with | nil=>rfl | cons a s ih=>change _::(lines s).denote val_ v=_::_;rw [ih]
theorem each_ {bound:Term k} {s:Code (k+1)} (v:Fin k→ℕ) {n:ℕ} (N:bound.eval v=n)
    (f:Fin n→List (Row ℕ)) (h:∀j:Fin n,s.denote val_ (extend v j.val)=f j):
    (Blocks.each bound s).denote val_ v=GlobalParityClockSchedule.loop_ n f:=by
  rw [Blocks.denote,N,←List.map_coe_finRange,List.flatMap_map]
  change (List.finRange n).flatMap _=(List.ofFn f).flatten
  rw [List.ofFn_eq_map];change (List.finRange n).flatMap _=(List.finRange n).flatMap f
  apply List.flatMap_congr;intro i _;exact h i
def literal_ (n:ℕ):Term k:=.constant n
def bitName (base vertex width digit:Term k):Term k:=(base.plus (vertex.times width)).plus digit
theorem bitName_val (base vertex width digit:Term k) (v:Fin k→ℕ):
    (bitName base vertex width digit).eval v=base.eval v+vertex.eval v*width.eval v+digit.eval v:=by
  change base.eval v+(vertex.times width).eval v+digit.eval v=_;rw [Term.times_value]
#print axioms each_
end Paper7.GlobalParityGateBlocks

