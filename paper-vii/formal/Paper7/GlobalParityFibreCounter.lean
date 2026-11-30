import Paper7.GlobalParityFlattenPositions
import Paper7.GlobalParityScopedBlocks

/-! A fibre size or its live prefix rank is obtained by scanning
literal occurrences. Only an equal actual variable number at an actual
position strictly before the requested cutoff emits a count symbol. -/
namespace Paper7.GlobalParityFibreCounter
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityClauseBlocks GlobalParityClauseIndex
def eq_ (a b:Term k) (yes no:Blocks A k):Blocks A k:=.test a b (.test b a yes no) no
theorem eq_val (f:∀{i},A i→(Fin i→ℕ)→X) (a b:Term k) (p q:Blocks A k) (v:Fin k→ℕ):
    (eq_ a b p q).denote f v=if a.eval v=b.eval v then p.denote f v else q.denote f v:=by
  simp only [eq_,Blocks.denote];split_ifs <;>first | rfl | omega
def hit (target cutoff:ℕ) (a:ℕ×(ℕ×Bool)):Bool:=decide (a.2.1=target ∧ a.1<cutoff)
def test_ (target cutoff:Term k) (a:Item k):Blocks (fun _=>Unit) k:=
  eq_ a.2.1 target (.test (a.1.plus (.constant 1)) cutoff (.one ()) .empty) .empty
def unitVal {k:ℕ} (_:Unit) (_:Fin k→ℕ):Unit:=()
theorem tested (m:ℕ→Bool) (target cutoff:Term k) (a:Item k) (v:Fin k→ℕ):
    (test_ target cutoff a).denote unitVal v=if hit (target.eval v) (cutoff.eval v) (value_ m a v) then [()] else []:=by
  rw [test_,eq_val];change (if a.2.1.eval v=target.eval v then _ else [])=if decide (a.2.1.eval v=target.eval v ∧ a.1.eval v<cutoff.eval v) then [()] else []
  by_cases same:a.2.1.eval v=target.eval v
  · rw [if_pos same,Blocks.denote];simp only [same,true_and,decide_eq_true_eq]
    change (if a.1.eval v+1≤cutoff.eval v then [()] else [])=if a.1.eval v<cutoff.eval v then [()] else []
    rfl
  · simp [same]
def marks (P:Blocks Item k) (target cutoff:Term k):Blocks (fun _=>Unit) k:=
  GlobalParityScopedBlocks.splice (fun r x=>test_ (target.rename r) (cutoff.rename r) x) P id
def count (P:Blocks Item k) (target cutoff:Term k):Printer Unit k:=(marks P target cutoff).emit (fun _=>letter ())
def amount (target cutoff:ℕ) (xs:List (ℕ×(ℕ×Bool))):ℕ:=(xs.filter (hit target cutoff)).length
theorem actual (m:ℕ→Bool) (P:Blocks Item k) (target cutoff:Term k) (v:Fin k→ℕ):
    ((count P target cutoff).text v).length=amount (target.eval v) (cutoff.eval v) (P.denote (value_ m) v):=by
  rw [count,mass unitVal (fun _=>letter ()) (fun _=>1) (fun _ _=>rfl)]
  have leaf {i:ℕ} (r:Fin k→Fin i) (x:Item i) (u:Fin i→ℕ):
      (test_ (target.rename r) (cutoff.rename r) x).denote unitVal u=
      (if hit (target.eval (u∘r)) (cutoff.eval (u∘r)) (value_ m x u) then [()] else []):=by rw [tested m,Term.renamed,Term.renamed]
  rw [marks,GlobalParityScopedBlocks.exact_ (value_ m) unitVal _ (fun env x=>if hit (target.eval env) (cutoff.eval env) x then [()] else []) leaf]
  change charge _ ((P.denote (value_ m) v).flatMap (fun x=>if hit (target.eval v) (cutoff.eval v) x then [()] else []))=_
  generalize P.denote (value_ m) v=l
  induction l with
  | nil=>rfl
  | cons h l ih=>rw [List.flatMap_cons,plus_,amount,List.filter_cons];split <;>simp_all [charge,amount,Nat.add_comm]
#print axioms actual
end Paper7.GlobalParityFibreCounter

