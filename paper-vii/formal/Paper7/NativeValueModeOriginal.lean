import Paper7.NativeValueModeJoint
import Paper7.NativeValueJointSumLaw

/-! Counting the one joint witness gives the sum of the source's
screened mode products on any supplied polynomially testable subset.
Both oracle layers can be replaced inside this same computation. -/
noncomputable section
namespace Paper7.NativeValueOracle.ModePool
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open scoped BigOperators
attribute [local irreducible] PermissionModulusLift.lifted Prints Computes Stage OneRound
attribute [local irreducible] PackedRows.width ModeLayout.width ChoiceGrid.N
set_option maxHeartbeats 500000
set_option Elab.async false
variable {α:Type} (base:α→Anchor) (ctx:α→Files.Word) (keep:Guesses base→Bool)
abbrev Anchor.K (a:Anchor):=Element a.v.q.s.scale a.v.w a.v.ell
abbrev Anchor.pickFin (a:Anchor):Fintype a.f.Pick:=Fintype.ofEquiv _ (MenuCodec.equiv a.f)
def Anchor.term (a:Anchor) (p:a.f.Pick):a.K:=Control.prefixValue (a.job p).values a.limit.val
def subtotal (a:α):(base a).K:=
  letI: Fintype (base a).f.Pick:=(base a).pickFin
  ∑p:(base a).f.Pick,if keep ⟨a,MenuCodec.code (base a).f p⟩ then (base a).term p else 0
def complete (a:α):Files.Word:=block (base a).v.q.s.scale (base a).v.w (base a).v.ell (subtotal base keep a)

def guessedTerm (a:α) (x:(base a).Guess):(base a).K:=
  if MenuCodec.yes (base a).f x && keep ⟨a,x⟩ then (base a).term (MenuCodec.pick (base a).f x) else 0

theorem split_sum (a:α): WeightedPaths.answer (joint base ctx keep) a=
    ∑x:(base a).Guess,guessedTerm base keep a x:=by
  classical
  let a0:=base a
  let R:=Integral a0.v.q.s.scale a0.v.ell
  let φ:R→+*a0.K:=WeightedPaths.reduced (joint base ctx keep) a
  let m: a0.Guess→ℕ:=fun x=>PackedRows.width (ModeLayout.width (jobs base)) ⟨a,x⟩
  let h:∀x,m x=masksSize base a:=fun x=>same_size base ⟨a,x⟩
  let val_:(x:a0.Guess)→(Fin (m x)→Bool)→R:=fun x y=>(ModeSum.domain (jobs base)).value ⟨a,x⟩ y
  let good:a0.Guess→Bool:=fun x=>MenuCodec.yes a0.f x && keep ⟨a,x⟩
  have law:=joint_sum φ (firstSize base a) (masksSize base a) m h val_ good
  apply law.trans
  apply Finset.sum_congr rfl;intro x _
  change (if good x=true then φ (∑y,val_ x y) else 0)=if good x=true then a0.term (MenuCodec.pick a0.f x) else 0
  split
  · exact ModeSum.actual (jobs base) ⟨a,x⟩
  · rfl

theorem actual (a:α):WeightedPaths.answer (joint base ctx keep) a=subtotal base keep a:=by
  classical
  let f:=(base a).f;let good:=fun x:(base a).Guess=>MenuCodec.yes f x=true
  letI:Fintype (base a).f.Pick:=(base a).pickFin
  let val_:=fun x:(base a).Guess=>if keep ⟨a,x⟩ then (base a).term (MenuCodec.pick f x) else 0
  rw [split_sum]
  calc
    _=∑x:(base a).Guess,if good x then val_ x else 0:=by
      apply Finset.sum_congr rfl;intro x _
      change (if MenuCodec.yes f x && keep ⟨a,x⟩ then (base a).term (MenuCodec.pick f x) else 0)=
        if MenuCodec.yes f x=true then (if keep ⟨a,x⟩ then (base a).term (MenuCodec.pick f x) else 0) else 0
      cases MenuCodec.yes f x <;>rfl
    _=∑x:{x:(base a).Guess//good x},val_ x.val:=by
      rw [←Finset.sum_filter,Finset.sum_subtype _ (p:=good) (by intro i;simp)]
    _=subtotal base keep a:=by
      let e:=MenuCodec.equiv f
      apply (e.symm.sum_comp (fun x=>val_ x.val)).symm.trans
      apply Finset.sum_congr rfl;intro p _
      change (if keep ⟨a,MenuCodec.code f p⟩ then (base a).term (MenuCodec.pick f (MenuCodec.code f p)) else 0)=_
      rw [MenuCodec.screen_code]

theorem original (test:Prints (tupleFile base ctx) (fun u=>[keep u])) (O:Input→ℕ) (std:CountCompiler.IsCount O)
    (roots:Archived.OriginalComputes (Mask.read_ (ModeMasks.site (jobs base)))):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧ OneRound (CountBits.oracle F) (src base ctx) (complete base keep):=by
  have M:=dimensions base ctx keep
  obtain ⟨F,mem,_,whole⟩:=WeightedPaths.original_file _ M O std (weight base ctx keep test O std roots)
  exact ⟨F,mem,whole.congr (fun a=>congrArg (block (base a).v.q.s.scale (base a).v.w (base a).v.ell) (actual base ctx keep a))⟩

theorem ordinary (test:Prints (tupleFile base ctx) (fun u=>[keep u])) (hyp:CountsInFP)
    (roots:Archived.OriginalComputes (Mask.read_ (ModeMasks.site (jobs base)))):Prints (src base ctx) (complete base keep):=by
  obtain ⟨O,sharp,std,_⟩:=CountCompiler.complete
  have whole:=WeightedPaths.ordinary_file _ (dimensions base ctx keep) hyp O std (hyp O sharp) (weight base ctx keep test O std roots)
  exact whole.congr (fun a=>congrArg (block (base a).v.q.s.scale (base a).v.w (base a).v.ell) (actual base ctx keep a))

end Paper7.NativeValueOracle.ModePool
#print axioms Paper7.NativeValueOracle.ModePool.actual
#print axioms Paper7.NativeValueOracle.ModePool.original
#print axioms Paper7.NativeValueOracle.ModePool.ordinary
