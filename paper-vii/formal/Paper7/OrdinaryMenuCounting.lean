import Paper7.NativeValueWeightedReadout
import Paper7.NativeValueOrdinaryCounting
/-! The threshold-verifier has no count oracle. It guesses one source port
assignment plus exactly the requested precision in extra binary digits.
Its single ordinary path count recovers the selected complete coordinate. -/
noncomputable section
namespace Paper7.NativeValueOracle.WeightedPaths
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages PermissionModulusSchedule
attribute [local irreducible] Prints Computes
variable {α:Type} (D:Domain α)

theorem ordinary_test (M:Dimensions D) (eval_:Prints (file D) (output D)):
    Prints (source D) (fun u=>[(array D u).verdict]):=by
  let src:=source D;let p:=copy src;let a:=fun u:Witness D=>u.1.a
  let left:=fun u:Witness D=>List.ofFn (GlobalParityModulusCoins.cut (D.bits (a u)) (D.w (a u)) u.2).1
  let right:=fun u:Witness D=>List.ofFn (GlobalParityModulusCoins.cut (D.bits (a u)) (D.w (a u)) u.2).2
  have whole:Prints src (fun u=>left u++right u):=p.second.congr (fun u=>List.ofFn_add)
  have amount:=p.first.first.then_ (M.choices.reindex a)
  have parts:Prints src (fun u=>pair (left u) (right u)):=(amount.both whole).then_
    (splitAt_ left right (fun u=>tally (D.bits (a u))) (fun _=>by simp only [tally,List.length_replicate,left,List.length_ofFn]))
  have raw:Prints src (fun u=>file D (choice D u)):=p.first.first.both parts.first
  have weight:=raw.then_ (eval_.reindex (choice D))
  have tag_:Prints src (fun u=>Weight.label (degree (D.s (a u))) u.1.r.val u.1.i.val):=
    (p.first.first.then_ (M.extension.reindex a)).both p.first.second
  have fresh:Prints src (fun u=>Weight.low (fields D u.1 u.2).2):=by
    apply parts.second.congr;intro u;apply congrArg List.ofFn;funext i
    change _=(GlobalParityModulusCoins.cut (D.bits (a u)) (D.w (a u)) u.2).2 i.rev.rev;rw [Fin.rev_rev]
  exact (tag_.both (fresh.both weight)).then_ (Weight.letter.reindex (array D))

theorem ordinary_coordinate (M:Dimensions D) (eval_:Prints (file D) (output D)):
    ∃F:Input→ℕ,ReductionLanguages.SharpP F ∧ ∀q:Cell D,
      (F (Fields.word (Cell.source D q)):FinitePrecision.Word (D.w q.a))=coord D q (answer D q.a):=by
  have n:Prints (Cell.source D) (fun q=>tally (q.N D)):=(copy _).first.then_ ((M.choices.tallyAdd M.precision).reindex Cell.a)
  obtain ⟨F,mem,card⟩:=Padding.ordinary (Cell.source D) (Cell.N D) n (fun u=>(array D u).verdict) (ordinary_test D M eval_)
  exact ⟨F,mem,fun q=>by rw [card,count D q]⟩

theorem selected_bit (M:Dimensions D) (eval_:Prints (file D) (output D)):
    ∃F:Input→ℕ,ReductionLanguages.SharpP F ∧ ∀q:Cell D,∀j:Fin (D.w q.a),
      (F (Fields.word (Cell.source D q))).testBit j.val=(coord D q (answer D q.a)).val.testBit j.val:=by
  obtain ⟨F,h,correct⟩:=ordinary_coordinate D M eval_
  refine ⟨F,h,?_⟩;intro q j
  have eq_:=congrArg ZMod.val (correct q);rw [ZMod.val_natCast] at eq_
  rw [←eq_,Nat.testBit_mod_two_pow];simp [j.isLt]
end Paper7.NativeValueOracle.WeightedPaths
#print axioms Paper7.NativeValueOracle.WeightedPaths.ordinary_coordinate
#print axioms Paper7.NativeValueOracle.WeightedPaths.selected_bit
