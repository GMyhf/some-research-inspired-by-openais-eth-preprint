import Paper7.NativeValueStages

/-! A single fixed outer counting machine for a sum of integral weights.
The witness is exactly one measured public-length choice and one fresh
threshold, and the whole weight must be obtained by a real O1 stage. -/
noncomputable section
namespace Paper7.NativeValueOracle.WeightedPaths
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages PermissionModulusSchedule
open scoped BigOperators
attribute [local irreducible] Prints Computes OneRound Stage
set_option maxHeartbeats 1600000

structure Domain (α:Type) where
  source:α→Files.Word
  s:α→ℕ
  w:α→ℕ
  ell:α→ℕ
  bits:α→ℕ
  value:(a:α)→(Fin (bits a)→Bool)→Integral (s a) (ell a)
variable {α:Type} (D:Domain α)
abbrev DWord (a:α):=Element (D.s a) (D.w a) (D.ell a)
abbrev Choice:=Padding.Var D.bits
abbrev reduced (a:α):=Placed.reduceAt (PermissionModulusLift.lifted (D.s a)) (D.w a) (D.ell a)
def answer (a:α):DWord D a:=reduced D a (∑x,D.value a x)
def file (v:Choice D):Files.Word:=pair (D.source v.1) (List.ofFn v.2)
def output (v:Choice D):Files.Word:=block (D.s v.1) (D.w v.1) (D.ell v.1) (reduced D v.1 (D.value v.1 v.2))
structure Cell where
  a:α
  r:Fin (D.ell a)
  i:Fin (degree (D.s a))
def Cell.source (q:Cell D):Files.Word:=pair (D.source q.a) (pair (tally q.r.val) (tally q.i.val))
def Cell.N (q:Cell D):ℕ:=D.bits q.a+D.w q.a
def coord (q:Cell D) (v:DWord D q.a):FinitePrecision.Word (D.w q.a):=
  PermissionJetRingRegisters.array _ (PermissionModulusLift.monic _) (real_degree _) v q.r.val q.i.val
abbrev Witness:=Padding.Var (Cell.N D)
def source (u:Witness D):Files.Word:=pair (Cell.source D u.1) (List.ofFn u.2)
def fields (q:Cell D):(Fin (q.N D)→Bool)≃((Fin (D.bits q.a)→Bool)×(Fin (D.w q.a)→Bool)):=
  (GlobalParityModulusCoins.cut _ _).trans ((Equiv.refl _).prodCongr (Contraction.reverseEquiv _))
def choice (u:Witness D):Choice D:=⟨u.1.a,(fields D u.1 u.2).1⟩
def array (u:Witness D):Weight.Array:=
  let a:=u.1.a
  ⟨D.w a,D.ell a,degree (D.s a),PermissionJetRingRegisters.array _ (PermissionModulusLift.monic _) (real_degree _)
    (reduced D a (D.value a (choice D u).2)),u.1.r,u.1.i,(fields D u.1 u.2).2⟩

theorem count (q:Cell D):coord D q (answer D q.a)=
    (Nat.card {y:Fin (q.N D)→Bool//(array D ⟨q,y⟩).verdict=true}:FinitePrecision.Word (D.w q.a)):=by
  let a:=q.a;let s:=D.s a;let ell:=D.ell a;let w:=D.w a
  let f:=PermissionModulusLift.lifted s;let hm:=PermissionModulusLift.monic s;let deg:=real_degree s
  let basis:=NativeOrder.twoBasis hm (show 0<f.natDegree by rw [deg];omega) ell
  let i':Fin (n0 s+1):=Fin.cast (dim s) q.i;let ix:=((finCongr deg).symm i',q.r)
  let mod_:=NativeWords.reduce (Integral s ell) w
  have coord_ (v:Integral s ell):coord D q (reduced D a v)=NativeCount.coordinate basis w ix (mod_ v):=by
    change PermissionJetRingRegisters.array f hm deg (Placed.reduceAt f w ell v) q.r i'= _
    rw [PermissionJetRingRegisters.component];exact NativeWordJet.original_coordinate f hm deg w ell (mod_ v) i' q.r
  let val_:=fun x:Fin (D.bits a)→Bool=>mod_ (D.value a x)
  let g:=fun (v:(Fin (D.bits a)→Bool)×(Fin w→Bool))=>FiniteThreshold.number v.2<(NativeCount.coordinate basis w ix (val_ v.1)).val
  have same (y:Fin (q.N D)→Bool):(array D ⟨q,y⟩).verdict=true ↔ g (fields D q y):=by
    change decide (FiniteThreshold.number (fields D q y).2<(coord D q (reduced D a (D.value a (fields D q y).1))).val)=true ↔ _
    rw [decide_eq_true_eq,coord_]
  rw [Nat.card_congr (Equiv.subtypeEquiv (fields D q) same)]
  unfold answer;rw [coord_,map_sum]
  exact NativeCount.threshold_paths basis w ix val_

structure Dimensions where
  choices:Prints D.source (fun a=>tally (D.bits a))
  precision:Prints D.source (fun a=>tally (D.w a))
  extension:Prints D.source (fun a=>tally (degree (D.s a)))
  jets:Prints D.source (fun a=>tally (D.ell a))

theorem staged (M:Dimensions D) (O:Input→ℕ) (std:CountCompiler.IsCount O) (run_:Stage O (file D) (output D)):
    Stage O (source D) (fun u=>[(array D u).verdict]):=by
  let src:=source D;let p:=copy src;let a:=fun u:Witness D=>u.1.a
  let left:=fun u:Witness D=>List.ofFn (GlobalParityModulusCoins.cut (D.bits (a u)) (D.w (a u)) u.2).1
  let right:=fun u:Witness D=>List.ofFn (GlobalParityModulusCoins.cut (D.bits (a u)) (D.w (a u)) u.2).2
  have whole:Prints src (fun u=>left u++right u):=p.second.congr (fun u=>List.ofFn_add)
  have amount:=p.first.first.then_ (M.choices.reindex a)
  have parts:Prints src (fun u=>pair (left u) (right u)):=(amount.both whole).then_
    (splitAt_ left right (fun u=>tally (D.bits (a u))) (fun _=>by simp only [tally,List.length_replicate,left,List.length_ofFn]))
  have raw:Prints src (fun u=>file D (choice D u)):=p.first.first.both parts.first
  have weight:=Stage.before raw.computes (run_.reindex (choice D))
  have tag_:Prints src (fun u=>Weight.label (degree (D.s (a u))) u.1.r.val u.1.i.val):=
    (p.first.first.then_ (M.extension.reindex a)).both p.first.second
  have fresh:Prints src (fun u=>Weight.low (fields D u.1 u.2).2):=by
    apply parts.second.congr;intro u;apply congrArg List.ofFn;funext i
    change _=(GlobalParityModulusCoins.cut (D.bits (a u)) (D.w (a u)) u.2).2 i.rev.rev;rw [Fin.rev_rev]
  have combined:Stage O src (fun u=>(array D u).source):=(Stage.ordinary O std tag_.computes).both O std
    ((Stage.ordinary O std fresh.computes).both O std weight)
  exact combined.after (Weight.letter.reindex (array D)).computes

theorem original (M:Dimensions D) (O:Input→ℕ) (std:CountCompiler.IsCount O) (run_:Stage O (file D) (output D)):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧ ∀q:Cell D,
     (F (Fields.word (Cell.source D q)):FinitePrecision.Word (D.w q.a))=coord D q (answer D q.a):=by
  have operation:=staged D M O std run_
  unfold Stage at operation
  obtain ⟨response,calls,suffix⟩:=operation
  have n:Prints (Cell.source D) (fun q=>tally (q.N D)):=(copy _).first.then_ ((M.choices.tallyAdd M.precision).reindex Cell.a)
  obtain ⟨F,member,counts⟩:=Padding.count O std (Cell.source D) (Cell.N D) n response _ calls suffix
  exact ⟨F,member,fun q=>by rw [counts,count D q]⟩

end Paper7.NativeValueOracle.WeightedPaths
#print axioms Paper7.NativeValueOracle.WeightedPaths.original
