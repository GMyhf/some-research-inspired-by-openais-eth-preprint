import Paper7.NativeValueModeAnchor
import Paper7.NativeValueWeightedReadout

/-! A single standard Boolean witness carries the screened mode and
all independent edge masks in its requested group prefix. The mask
length is fixed by the live parent geometry, also for rejected modes. -/
noncomputable section
namespace Paper7.NativeValueOracle.ModePool
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open scoped BigOperators
attribute [local irreducible] PermissionModulusLift.lifted Prints Computes Stage
set_option maxHeartbeats 300000
set_option Elab.async false
variable {α:Type} (base:α→Anchor) (ctx:α→Files.Word)
abbrev firstSize (a:α):=ChoiceGrid.N MenuCodec.grid (base a).f
abbrev zeroJob (a:α):=(base a).zero
abbrev masksSize (a:α):=PackedRows.width (ModeLayout.width (zeroJob base)) a
theorem same_row (u:Guesses base) (g:Fin 64):ModeLayout.width (jobs base) u g=ModeLayout.width (zeroJob base) u.1 g:=by
  unfold ModeLayout.width
  change (if g.val<(base u.1).limit.val then ((base u.1).v.change g).q.geometry.E else 0)=_
  rfl
theorem same_size (u:Guesses base):PackedRows.width (ModeLayout.width (jobs base)) u=masksSize base u.1:=by
  apply Finset.sum_congr rfl;intro g _;exact same_row base u g
attribute [local irreducible] PackedRows.width ModeLayout.width ChoiceGrid.N

def totalSize (a:α):ℕ:=firstSize base a+masksSize base a
abbrev Draw:=Padding.Var (totalSize base)
def cut (v:Draw base):=((GlobalParityModulusCoins.cut (firstSize base v.1) (masksSize base v.1)) v.2)
def guess (v:Draw base):Guesses base:=⟨v.1,(cut base v).1⟩
def masks (v:Draw base):WeightedPaths.Choice (ModeSum.domain (jobs base)):=by
  refine ⟨guess base v,?_⟩
  change Fin (PackedRows.width (ModeLayout.width (jobs base)) (guess base v))→Bool
  have h:PackedRows.width (ModeLayout.width (jobs base)) (guess base v)=masksSize base v.1:=same_size base (guess base v)
  exact fun i=>(cut base v).2 (Fin.cast h i)
def rawDraw (v:Draw base):Files.Word:=pair (src base ctx v.1) (List.ofFn v.2)

theorem zero_ticket:Prints (src base ctx) (GroupProduct.raw (zeroJob base)):=by
  let s:=src base ctx
  have zeros:Prints s (fun a=>List.ofFn (MenuCodec.blank (base a).f)):=by
    apply ((width base ctx).then_ (substitute _ (fun _=>[false]))).congr;intro a
    rw [←List.map_eq_flatMap,List.map_const',tally,List.length_replicate,MenuCodec.blank_words,List.ofFn_const]
  exact ((copy s).both zeros).then_ ((ticket base ctx).reindex (fun a=>⟨a,MenuCodec.blank (base a).f⟩))

theorem lengths:Prints (src base ctx) (fun a=>tally (totalSize base a)):=
  (width base ctx).tallyAdd ((zero_ticket base ctx).then_ (ModeSum.dimensions (zeroJob base)).choices)

theorem split:Prints (rawDraw base ctx) (fun v=>pair (List.ofFn (cut base v).1) (List.ofFn (cut base v).2)):=by
  let s:=rawDraw base ctx;let left:=fun v:Draw base=>List.ofFn (cut base v).1;let right:=fun v:Draw base=>List.ofFn (cut base v).2
  have whole:Prints s (fun v=>left v++right v):=(copy s).second.congr (fun _=>List.ofFn_add)
  have len:Prints s (fun v=>tally (firstSize base v.1)):=(copy s).first.then_ ((width base ctx).reindex Sigma.fst)
  exact (len.both whole).then_ (splitAt_ left right _ (fun _=>by simp only [tally,List.length_replicate,left,List.length_ofFn]))

theorem guessed:Prints (rawDraw base ctx) (fun v=>tupleFile base ctx (guess base v)):=by
  change Prints (rawDraw base ctx) (fun v=>pair (src base ctx v.1) (List.ofFn (cut base v).1))
  exact (copy (rawDraw base ctx)).first.both (split base ctx).first

theorem cast_word {b c:ℕ} (h:b=c) (v:Fin c→Bool):List.ofFn (fun i:Fin b=>v (i.cast h))=List.ofFn v:=by
  subst c;rfl

theorem masked:Prints (rawDraw base ctx) (fun v=>WeightedPaths.file (ModeSum.domain (jobs base)) (masks base v)):=
  ((guessed base ctx).then_ ((ticket base ctx).reindex (guess base))).both ((split base ctx).second.congr
    (fun v=>(cast_word (same_size base (guess base v)) (cut base v).2).symm))

def accepted (keep:Guesses base→Bool) (v:Draw base):Bool:=
  MenuCodec.yes (base v.1).f (cut base v).1 && keep (guess base v)

def joint (keep:Guesses base→Bool):WeightedPaths.Domain α where
  source:=src base ctx
  s:=fun a=>(base a).v.q.s.scale
  w:=fun a=>(base a).v.w
  ell:=fun a=>(base a).v.ell
  bits:=totalSize base
  value:=fun a y=>let v:Draw base:=⟨a,y⟩;let q:=masks base v
                  if accepted base keep v then (ModeSum.domain (jobs base)).value q.1 q.2 else 0

theorem dimensions (keep:Guesses base→Bool):WeightedPaths.Dimensions (joint base ctx keep):=by
  let aux:=ModeSum.dimensions (zeroJob base);let t:=zero_ticket base ctx
  exact ⟨lengths base ctx,t.then_ aux.precision,t.then_ aux.extension,t.then_ aux.jets⟩

theorem accepted_file (keep:Guesses base→Bool) (test:Prints (tupleFile base ctx) (fun u=>[keep u])):
    Prints (rawDraw base ctx) (fun v=>[accepted base keep v]):=
  (guessed base ctx).then_ ((ChoiceGrid.and_ (flag base ctx) test).reindex (guess base))

theorem zero_file:Prints (rawDraw base ctx) (fun v=>block (base v.1).v.q.s.scale (base v.1).v.w (base v.1).v.ell 0):=by
  let s:=rawDraw base ctx;let vis:=fun v:Draw base=>(base v.1).v
  have node:Prints s (fun v=>(vis v).point.file):=(copy s).first.first.first.second.then_ (Visit.point_.reindex vis)
  exact node.then_ ((NodePoint.seed false).reindex (fun v:Draw base=>(vis v).point))

theorem weight (keep:Guesses base→Bool) (test:Prints (tupleFile base ctx) (fun u=>[keep u]))
    (O:Input→ℕ) (std:CountCompiler.IsCount O)
    (roots:Archived.OriginalComputes (Mask.read_ (ModeMasks.site (jobs base)))):
    Stage O (WeightedPaths.file (joint base ctx keep)) (WeightedPaths.output (joint base ctx keep)):=by
  let op:=ModeSum.weight_file (jobs base) O std roots
  have act:=Stage.before (masked base ctx).computes (op.reindex (masks base))
  have out:Stage O (rawDraw base ctx) _:=Stage.choose O std (accepted_file base ctx keep test) act
    (Stage.ordinary O std (zero_file base ctx).computes)
  apply out.congr;intro v;obtain ⟨a,w⟩:=v
  change (if accepted base keep ⟨a,w⟩=true then _ else _)=
    block _ _ _ (WeightedPaths.reduced (joint base ctx keep) a
      (if accepted base keep ⟨a,w⟩=true then _ else _))
  by_cases h:accepted base keep ⟨a,w⟩=true
  · rw [if_pos h,if_pos h];rfl
  · rw [if_neg h,if_neg h,map_zero];rfl

end Paper7.NativeValueOracle.ModePool
#print axioms Paper7.NativeValueOracle.ModePool.same_size
#print axioms Paper7.NativeValueOracle.ModePool.weight
