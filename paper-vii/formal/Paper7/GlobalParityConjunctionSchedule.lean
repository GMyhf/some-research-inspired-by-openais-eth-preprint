import Paper7.GlobalParityGateBlocks
import Paper7.GlobalParityReverseBlocks

/-! The original right-associated conjunction places all children
before the seed. The reverse pass emits one AND per child using the
true row count of the suffix circuit as its operand. -/
namespace Paper7.GlobalParityConjunctionSchedule
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityGateBlocks GlobalParityMatchingRecords GlobalParityTruthRecords
def width_ (f:X→List (Row ℕ)) (x:X):=(f x).length+1
def and_ (i:ℕ):Row ℕ:=.binary (· && ·) i 0
theorem size_ (f:X→List (Row ℕ)) (l:List X):
    (conjunction (l.map f)).length=1+charge (width_ f) l:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp only [List.map_cons,conjunction,join,List.length_append,List.length_cons,List.length_nil,ih,charge,List.sum_cons,width_];omega
theorem closed (f:X→List (Row ℕ)) (l:List X):
    conjunction (l.map f)=l.flatMap f++[.constant true]++(tag (width_ f) 1 l.reverse).map (fun z=>and_ z.1):=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [List.map_cons,conjunction,join,size_,ih,List.flatMap_cons,List.reverse_cons,GlobalParityWeightedPositions.joined,List.map_append]
    have same:charge (width_ f) l.reverse=charge (width_ f) l:=by simp [charge,List.map_reverse]
    rw [same];simp only [tag,List.map_cons,List.map_nil,List.append_assoc];rfl
variable {A:ℕ→Type} (val_:∀{k},A k→(Fin k→ℕ)→X)
variable (mv:∀{k m},(Fin k→Fin m)→A k→A m) (body:∀{k},A k→Code k) (f:X→List (Row ℕ))
def bill {k:ℕ} (a:A k):Printer Unit k:=WordSimulation.MultiTape.CounterCode.Stmt.Emitter.append ((body a).emit cost) (letter ())
def emitAnd {k:ℕ} (x:Term k×A k):Code k:=line (.bin (· && ·) x.1 (.constant 0))
def build (p:Blocks A d):Code d:=.append (.append (p.bind body) (line (.constant true)))
  ((locate mv (bill body) (GlobalParityReverseBlocks.backward mv p id) id (.constant 1)).bind emitAnd)
variable (moved:∀{k m} (r:Fin k→Fin m) (a:A k) (v:Fin m→ℕ),val_ (mv r a) v=val_ a (v∘r))
variable (rule:∀{k} (a:A k) (v:Fin k→ℕ),(body a).denote GlobalParityGateBlocks.val_ v=f (val_ a v))
include rule in
theorem billed (a:A k) (v:Fin k→ℕ):(bill body a).text v=List.replicate (width_ f (val_ a v)) ():=by
  apply List.ext_getElem
  · change (((body a).emit cost).text v++[()]).length=_
    rw [List.length_append,List.length_replicate,mass GlobalParityGateBlocks.val_ cost (fun _=>1) charged,rule]
    simp [width_,charge]
  · intros;rfl
include moved rule in
theorem correct (p:Blocks A d) (v:Fin d→ℕ):(build mv body p).denote GlobalParityGateBlocks.val_ v=conjunction ((p.denote val_ v).map f):=by
  let R:=GlobalParityReverseBlocks.backward mv p id
  let L:=locate mv (bill body) R id (.constant 1)
  have head_:=Blocks.bound val_ GlobalParityGateBlocks.val_ body f rule p v
  have rev_:R.denote val_ v=(p.denote val_ v).reverse:=GlobalParityReverseBlocks.exact_ mv val_ moved p id v
  have ind_:L.denote (GlobalParityLocatedBlocks.valued val_) v=tag (width_ f) 1 (R.denote val_ v):=GlobalParityLocatedBlocks.correct val_ mv (bill body) (width_ f) moved (billed val_ body f rule) R id (.constant 1) v
  have end_: (L.bind emitAnd).denote GlobalParityGateBlocks.val_ v=(L.denote (GlobalParityLocatedBlocks.valued val_) v).map (fun z=>and_ z.1):=by
    rw [Blocks.bound (GlobalParityLocatedBlocks.valued val_) GlobalParityGateBlocks.val_ emitAnd (fun z=>[and_ z.1]) (fun _ _=>rfl),List.map_eq_flatMap]
  change ((p.bind body).denote _ v++[_])++(L.bind emitAnd).denote _ v=_
  rw [head_,end_,ind_,rev_,closed];rfl
#print axioms correct
end Paper7.GlobalParityConjunctionSchedule

