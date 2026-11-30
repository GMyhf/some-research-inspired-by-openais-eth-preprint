import Paper7.NativeValueCommonCoordinates

/-! Public group products, tuple prefixes, independent-X,Y probes,
local interpolation and the complete parent Hermite calculation all
reuse the same tagged accepting-path oracle as their coordinates. -/
noncomputable section
namespace Paper7.NativeValueOracle.Common
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf RingFiles NativeDfsLagrange.Original
  CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
attribute [local irreducible] Prints Computes OneRound PermissionModulusLift.lifted
set_option maxHeartbeats 1150000
variable {α:Type} (O:Input→ℕ) (std:CountCompiler.IsCount O)
include std

theorem group (job:α→GroupProduct.Job) (roots:Archived.OriginalComputes (Mask.read_ (GroupProduct.child job))):
    Upper O (Addresses.groups job):=by
  obtain ⟨P,p,read_⟩:=contraction O std (GroupProduct.child job) roots
  refine ⟨P,p,fun F c=>?_⟩
  let s:=GroupProduct.raw job
  have entries:=OneRound.before (GroupProduct.child_source job).computes (read_ F c)
  have n:Prints s (fun a=>tally (job a).limit.val):=(copy s).second
  have bank:OneRound (CountBits.oracle F) s (fun a=>(job a).bank.data):=
    OneRound.many s (fun a=>(job a).limit.val) (fun a i=>(job a).bank.row i) n entries
  let both_:=fun a=>pair (s a) (job a).bank.data
  have prepare:=((copy both_).first.then_ (GroupProduct.shape.reindex job)).both (copy both_).second
  have result:Post (CountBits.oracle F) s (fun a=>(job a).bank.answer):=
    ⟨_,bank,prepare.computes.then_ (Factors.product_file.reindex (fun a=>(job a).bank))⟩
  exact Post.congr result (fun a=>(job a).finished)

theorem mode (z:α→ModePool.Anchor) (ctx:α→Files.Word) (keep:ModePool.Guesses z→Bool)
    (test:Prints (ModePool.tupleFile z ctx) (fun p=>[keep p]))
    (roots:Archived.OriginalComputes (Mask.read_ (ModeMasks.site (ModePool.jobs z)))):
    One O (ModePool.src z ctx) (ModePool.complete z keep):=
  agree (weighted O std _ (ModePool.dimensions z ctx keep) (ModePool.weight z ctx keep test O std roots))
    (fun a=>congrArg (block (z a).v.q.s.scale (z a).v.w (z a).v.ell) (ModePool.actual z ctx keep a))

theorem prefix_ (z:α→ModePool.Anchor) (endAt:(a:α)→(z a).f.Pick)
    (roots:Archived.OriginalComputes (Mask.read_ (ModeMasks.site (ModePool.jobs z)))):
    One O (ModeCut.raw z endAt) (ModeCut.value z endAt):=
  agree (mode O std z _ _ (ModeCut.membership z (ModeCut.stop z endAt) (ModeCut.stops z endAt)) roots)
    (fun a=>congrArg (block (z a).v.q.s.scale (z a).v.w (z a).v.ell) (ModeCut.prefix_eq z endAt a))

theorem probe (z:α→ModeSample.At) (roots:ProbeDirect.Sources z):One O (ModeSample.file z) (ModeSample.value z):=
  agree (weighted O std _ (ProbeDirect.dimensions z) (ProbeDirect.inner z O std roots))
    (fun a=>congrArg (block _ _ _) (ProbeDirect.result z a))

theorem jet (z:α→PublicLagrange.At) (roots:ProbeDirect.Sources (PublicLagrange.query z)):
    Upper O (Addresses.jets z):=by
  obtain ⟨P,p,read_⟩:=probe O std (PublicLagrange.query z) roots
  refine ⟨P,p,fun F c=>?_⟩
  have ans:=PublicLagrange.ordinates z (read_ F c)
  let saved:=fun a=>pair (PublicLagrange.file z a) (PublicLagrange.sampled (z a)).data
  exact ⟨_,ans,((copy saved).first.second.both (copy saved).second).computes.then_
    (Sampled.lagrange.reindex (fun a=>PublicLagrange.sampled (z a))).computes⟩

theorem parent (z:α→Level) (roots:DirectInterpolation.Sources z):Upper O (Addresses.parent z):=by
  obtain ⟨P,p,read_⟩:=probe O std (PublicHermite.sample_ z) roots
  refine ⟨P,p,fun F c=>?_⟩
  have fold_:=Post.many (PublicHermite.raw z) (PublicHermite.size_ z) (fun a j=>PublicHermite.retained z ⟨a,j⟩)
    (PublicSweep.high.reindex z) (PublicHermite.each z (read_ F c))
  have rows:Post (CountBits.oracle F) (PublicHermite.raw z) (PublicHermite.table_ z):=fold_.congr (fun a=>PublicSweep.stream (z a))
  exact (PublicHermite.with_public rows (copy _).second).after (PublicHermite.decode z)

end Paper7.NativeValueOracle.Common
#print axioms Paper7.NativeValueOracle.Common.group
#print axioms Paper7.NativeValueOracle.Common.probe
#print axioms Paper7.NativeValueOracle.Common.parent
