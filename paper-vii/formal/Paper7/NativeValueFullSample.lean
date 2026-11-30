import Paper7.NativeValueModeOriginal

/-! All legal modes and all 64 groups give the original sample at a
specified actual mesh point and probe. The same finite word is the
evaluation of the original deformed local polynomial at that probe. -/
noncomputable section
namespace Paper7.NativeValueOracle.ModeSample
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original NativeDfsBudget NativePhysicalSlots NativePhysicalSlots.Packing CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open scoped BigOperators
attribute [local irreducible] PermissionModulusLift.lifted Prints Computes Stage OneRound
set_option maxHeartbeats 800000
structure At where
  level:Level
  t:level.z.points
  j:Fin (level.q t).N
def anchor (q:At):ModePool.Anchor:=⟨q.level.h,(q.level.q q.t).visit q.j,(q.level.q q.t).pos,q.level.hist,q.level.ok,⟨64,by decide⟩⟩
def all_ (_:ModePool.Guesses anchor):Bool:=true
def ctx (_:At):Files.Word:=[]
def raw (q:At):Files.Word:=pair (pair q.level.z.rootDims (q.level.q q.t).node.file) (tally q.j.val)
def word (q:At):Files.Word:=block q.level.s.scale (q.level.w q.t) q.level.z.ell ((q.level.q q.t).sample (q.level.values q.t) q.j.val)

theorem original_sum (q:At):ModePool.subtotal anchor all_ q=(q.level.q q.t).sample (q.level.values q.t) q.j.val:=by
  classical
  let b:=q.level;let t:=q.t;let j:=q.j;let a:=anchor q;let f:=a.f
  let s:=symbols (labels f.tag) f.d
  let e:=NativeDfsBudget.Original.equivalence s f.d.val f.n f.m
  letI:Fintype a.f.Pick:=a.pickFin
  unfold ModePool.subtotal;rw [Control.Probes.sample,dif_pos q.j.isLt]
  change (∑p:a.f.Pick,if true=true then a.term p else 0)=Control.probeValue _ _
  simp only [ite_true]
  apply (e.sum_comp a.term).symm.trans
  apply Finset.sum_congr rfl;intro c _
  exact Control.prefix_prod (b.values t j (NativeDfsBudget.Original.write s c))

theorem ordinate (q:At):ModePool.subtotal anchor all_ q=q.level.φ q.t ((NativeShadow.localPoly q.level.F q.t).eval (q.level.arg q.j.val)):=
  (original_sum q).trans (q.level.ordinate q.t q.j)

theorem source:Prints raw (ModePool.src anchor ctx):=by
  let p:=copy raw
  have group:=p.first.second.both (constant raw [])
  have vis:=group.both p.second
  exact ((p.first.first.both vis).both (constant raw (tally 64))).both (constant raw [])

variable {α:Type} (asked:α→At)
abbrev liveAt (a:α):=anchor (asked a)
def file (a:α):Files.Word:=raw (asked a)
def value (a:α):Files.Word:=word (asked a)
def any_ (_:ModePool.Guesses (liveAt asked)):Bool:=true

theorem original (O:Input→ℕ) (std:CountCompiler.IsCount O)
    (roots:Archived.OriginalComputes (Mask.read_ (ModeMasks.site (ModePool.jobs (liveAt asked))))):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧ OneRound (CountBits.oracle F) (file asked) (value asked):=by
  obtain ⟨F,member,whole⟩:=ModePool.original (liveAt asked) (fun _=>[]) (any_ asked) (constant _ [true]) O std roots
  exact ⟨F,member,(OneRound.before (source.reindex asked).computes whole).congr (fun a=>congrArg (block _ _ _) (original_sum (asked a)))⟩

theorem ordinary (hyp:CountsInFP) (roots:Archived.OriginalComputes (Mask.read_ (ModeMasks.site (ModePool.jobs (liveAt asked))))):
    Prints (file asked) (value asked):=((source.reindex asked).then_ (ModePool.ordinary (liveAt asked) (fun _=>[])
      (any_ asked) (constant _ [true]) hyp roots)).congr (fun a=>congrArg (block _ _ _) (original_sum (asked a)))

end Paper7.NativeValueOracle.ModeSample
#print axioms Paper7.NativeValueOracle.ModeSample.ordinary
#print axioms Paper7.NativeValueOracle.ModeSample.ordinate
