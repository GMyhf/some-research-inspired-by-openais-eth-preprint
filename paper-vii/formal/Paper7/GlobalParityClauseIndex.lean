import Paper7.GlobalParityClauseBlocks
import Paper7.GlobalParityScopedBlocks
import Paper7.GlobalParityReverseBlocks
import Paper7.AlgebraPermissionExposedSourceOrdinal

/-! Clause widths measure global occurrence addresses. A literal at
position j in a visited row receives the measured prefix plus j. This
traversal is independent of the cells used for permission polarities. -/
namespace Paper7.GlobalParityClauseIndex
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityClauseBlocks
def keys (c:Cl d):Printer Unit d:=forBound (.constant c.length) (letter ())
theorem keys_ (m:ℕ→Bool) (c:Cl d) (v:Fin d→ℕ):(keys c).text v=List.replicate (clauseValue m c v).length ():=by
  rw [keys,repeated];change (List.range c.length).flatMap (fun _=>[()])=_
  rw [DNNF.Explicit.PinnedFile.singletons,List.map_const'];simp [clauseValue]
abbrev Item (k:ℕ):=Term k×Lit k
def value_ (m:ℕ→Bool) {k:ℕ}:Item k→(Fin k→ℕ)→ℕ×(ℕ×Bool):=GlobalParityLocatedBlocks.valued (litValue m)
def move {k e:ℕ} (f:Fin k→Fin e) (x:Item k):Item e:=(x.1.rename f,moveL f x.2)
theorem moved (m:ℕ→Bool) (f:Fin k→Fin e) (x:Item k) (v:Fin e→ℕ):
    value_ m (move f x) v=value_ m x (v∘f):=by
  change ((x.1.rename f).eval v,litValue m (moveL f x.2) v)=_;rw [Term.renamed,movedL];rfl
def elems (b:Term d):Cl d→Blocks Item d
  | []=>.empty
  | x::c=>.append (.one (b,x)) (elems (b.plus (.constant 1)) c)
theorem elems_ (m:ℕ→Bool) (b:Term d) (c:Cl d) (v:Fin d→ℕ):
    (elems b c).denote (value_ m) v=tag (fun _=>1) (b.eval v) (clauseValue m c v):=by
  induction c generalizing b with
  | nil=>rfl
  | cons x c ih=>change _::(elems _ c).denote _ v=_::_;rw [ih];rfl
def literalPositions (p:Blocks Cl d):Blocks Item d:=
  (locate moveC keys p id (.constant 0)).bind (fun x=>elems x.1 x.2)
theorem flat (p:List (List X)) (n:ℕ):
    (tag List.length n p).flatMap (fun y=>tag (fun _=>1) y.1 y.2)=tag (fun _=>1) n p.flatten:=by
  induction p generalizing n with
  | nil=>rfl
  | cons x p ih=>rw [tag,List.flatMap_cons,List.flatten_cons,joined,ih];simp [charge]
theorem original (m:ℕ→Bool) (p:Blocks Cl d) (v:Fin d→ℕ):
    (literalPositions p).denote (value_ m) v=tag (fun _=>1) 0 (p.denote (clauseValue m) v).flatten:=by
  let z:=locate moveC keys p id (.constant 0)
  have reached:z.denote (GlobalParityLocatedBlocks.valued (clauseValue m)) v=tag List.length 0 (p.denote (clauseValue m) v):=
    GlobalParityLocatedBlocks.correct (clauseValue m) moveC keys List.length (movedC m) (keys_ m) p id (.constant 0) v
  change (z.bind _).denote _ v=_
  rw [Blocks.bound (GlobalParityLocatedBlocks.valued (clauseValue m)) (value_ m) (fun x=>elems x.1 x.2)
    (fun a=>tag (fun _=>1) a.1 a.2) (fun x w=>elems_ m x.1 x.2 w),reached,flat]
#print axioms original
end Paper7.GlobalParityClauseIndex

