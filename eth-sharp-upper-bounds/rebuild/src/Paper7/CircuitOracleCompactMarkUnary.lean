import Paper7.CircuitOracleCompactMarkFields

namespace Paper7.CircuitLanguages.Relativized.Counter.MarkScan
open Preparation Control WordSimulation.MultiTape

inductive Counted where | width | args
def Counted.edit:Counted→Edits | .width=>{width:=.right} | .args=>{args:=.right}
def Counted.bump (c : Counted) (s : Bank) (n : ℕ):Bank:=match c with
  | .width=>{(s.consume n) with width:=s.width+n}
  | .args=>{(s.consume n) with args:=s.args+n}
theorem bump_zero (c : Counted) (s : Bank):c.bump s 0=s:=by cases c <;>cases s <;>rfl
theorem bump_step (c : Counted) (s : Bank) (n : ℕ):c.bump (c.edit.apply s) n=c.bump s (n+1):=by
  cases c <;>cases s <;>simp [Counted.bump,Counted.edit,Edits.apply,Bank.consume,Move.nat,Nat.sub_sub,Nat.add_assoc,Nat.add_comm 1]
def ones (c : Counted):=loopPiece looking (step .literal c.edit)
theorem scanned (c : Counted) (n : ℕ) (s : Bank) (l tail o : Word) (A : Word→Bool):
    let v:=List.replicate n true
    Runs (ones c) (Fields.word (l++(v++false::tail))) A (state l o s)
      (state (l++v) (o++marked .literal v) (c.bump s n)) (7*n):=by
  induction n generalizing s l o with
  | zero=>
    simp only [List.replicate_zero,List.nil_append,List.append_nil,bump_zero,marked,List.flatMap_nil,Nat.mul_zero]
    exact finish (look l tail o false s)
  | succ n ih=>
    let v:=List.replicate n true
    let r:=v++false::tail
    have first:=one .literal c.edit true s l r o A
    have rest:=ih (c.edit.apply s) (l++[true]) (o++cell .literal true)
    rw [bump_step] at rest
    simp only [List.append_assoc,List.singleton_append] at first rest
    have path:=again (look l r o true s) first rest
    simpa only [ones,v,r,List.replicate_succ,List.cons_append,marked,List.flatMap_cons,List.append_assoc,Nat.mul_succ,Nat.add_comm 7 (7*n)] using path

def unary (c : Counted):=(ones c).thenDo (step .literal {})
theorem unary_run (c : Counted) (n : ℕ) (s : Bank):
    Reads (unary c) (Fields.unary n) s ((c.bump s n).consume 1) (marked .literal (Fields.unary n)) (7*n+1+5):=by
  intro l tail o A
  let v:=List.replicate n true
  have first:=scanned c n s l tail o A
  have last:=one .literal {} false (c.bump s n) (l++v) tail (o++marked .literal v) A
  simp only [List.append_assoc,List.singleton_append] at last
  have path:=run_join first last
  simpa only [unary,Fields.unary,v,marked,List.flatMap_append,List.flatMap_singleton,List.append_assoc,List.singleton_append] using path

end Paper7.CircuitLanguages.Relativized.Counter.MarkScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.MarkScan.unary_run
