import Paper7.CircuitOracleCompactTokens
import Paper7.CircuitLanguageCounterChoice
import Paper7.CircuitLanguageCounterTransfers

/-! A cursor trace is stable under arbitrary real input prefixes,
remaining bytes and previously written output. A scanned cell carries
two mark bits followed by its original data bit. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.MarkScan
open Preparation Control WordSimulation.MultiTape

structure Bank where
  width : ℕ
  remaining : ℕ
  args : ℕ
  field : ℕ
def registers (s : Bank) (i : Fin 13):=if i=10 then s.width else if i=11 then s.remaining else if i=12 then s.args else if i=0 then s.field else 0
def state (l o : Word) (s : Bank):Data 13:=⟨l.length,registers s,o⟩
def Reads (P : Piece 13) (xs : Word) (s t : Bank) (out : Word) (T : ℕ):Prop:=
  ∀l tail old : Word,∀A : Word→Bool,Runs P (Fields.word (l++(xs++tail))) A (state l old s) (state (l++xs) (old++out) t) T

theorem join {P Q : Piece 13} {xs ys a b : Word} {s u v : Bank} {T R : ℕ}
    (p : Reads P xs s u a T) (q : Reads Q ys u v b R):
    Reads (P.thenDo Q) (xs++ys) s v (a++b) (T+1+R):=by
  intro l tail old A
  have first:=p l (ys++tail) old A
  have last:=q (l++xs) tail (old++a) A
  simp only [List.append_assoc] at first last ⊢
  exact run_join first last

theorem more {P : Piece 13} {xs out : Word} {s t : Bank} {T R : ℕ} (p : Reads P xs s t out T) (le:T≤R):Reads P xs s t out R:=
  fun l tail old A=>run_more (p l tail old A) le

inductive Mark where | literal | live | dummy | rest deriving DecidableEq
def Mark.bits : Mark→Word
  | .literal=>[false,false] | .live=>[true,false] | .dummy=>[true,true] | .rest=>[false,true]
def cell (m : Mark) (b : Bool):=m.bits++[b]
structure Edits where
  width : Move := .stay
  args : Move := .stay
  field : Move := .stay

def Edits.motions (a : Edits) (i : Fin 13):=if i=10 then a.width else if i=11 then .left else if i=12 then a.args else if i=0 then a.field else .stay
def Edits.apply (a : Edits) (s : Bank):Bank:=⟨a.width.nat s.width,s.remaining-1,a.args.nat s.args,a.field.nat s.field⟩
def action (a : Edits) (snap : Snap 13):Micro 13:=⟨.right,a.motions,some snap.value⟩
def step (m : Mark) (a : Edits):Piece 13:=(Piece.write m.bits).thenDo (.ofCode (single (action a)))

theorem one (m : Mark) (a : Edits) (b : Bool) (s : Bank):Reads (step m a) [b] s (a.apply s) (cell m b) 5:=by
  intro l tail old A
  let x:=Fields.word (l++b::tail)
  let mid:=state l (old++m.bits) s
  have first:=run_write m.bits x A (state l old s)
  have last:=actual (action a) x A mid
  have eq:effect (action a (snapshot x (mid.atPC (0:Fin 2)))) mid=state (l++[b]) (old++cell m b) (a.apply s):=by
    unfold effect state
    congr 1
    · simp [action,mid,state,Move.int,Move.code,displacement]
    · funext i;fin_cases i <;>simp +decide [mid,state,action,Edits.motions,Edits.apply,registers,Move.nat]
    · simp [action,snapshot,mid,state,Data.atPC,x,Tagged.at_first,cell,List.append_assoc]
  rw [eq] at last
  have both:=run_join first last
  have len:m.bits.length=2:=by cases m <;>rfl
  rw [len] at both
  exact both

end Paper7.CircuitLanguages.Relativized.Counter.MarkScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.MarkScan.one

