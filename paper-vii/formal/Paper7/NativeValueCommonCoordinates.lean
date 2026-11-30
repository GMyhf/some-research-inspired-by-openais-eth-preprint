import Paper7.NativeValueCommonCounts

/-! Tagged outer-count coordinates for ordinary descendant contractions,
general weighted independent guesses and any requested leaf subset.
All readouts use the physically emitted encoding of the same outer
verifier's input. -/
noncomputable section
namespace Paper7.NativeValueOracle.Common
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.History NativeDfsLeaf RingFiles
  CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
attribute [local irreducible] Prints Computes OneRound PermissionModulusLift.lifted
set_option maxHeartbeats 1300000

def One {α:Type} (O:Input→ℕ) (s v:α→Files.Word):Prop:=∃P:Problem,Checked O P ∧
    ∀F:Input→ℕ,Coding F P→OneRound (CountBits.oracle F) s v
theorem upper_one {O:Input→ℕ} {D:Addresses.Family} (h:One O D.source D.value):Upper O D:=by
  obtain ⟨P,p,read_⟩:=h;exact ⟨P,p,fun F c=>ofRound (read_ F c)⟩
theorem agree {α:Type} {O:Input→ℕ} {s a b:α→Files.Word} (h:One O s a) (same:∀x,a x=b x):One O s b:=by
  obtain ⟨P,p,read_⟩:=h;exact ⟨P,p,fun F c=>(read_ F c).congr same⟩
variable {α:Type} (O:Input→ℕ) (std:CountCompiler.IsCount O)
include std

theorem contraction (z:α→Leaf) (roots:Archived.OriginalComputes (Mask.read_ z)):
    One O (fun a=>(z a).r.source) (fun a=>(z a).file):=by
  let P:Problem:=⟨Contraction.Address z,Contraction.Address.file z,Contraction.Address.N z,
    fun p=>(Contraction.test z p).array.verdict⟩
  have h:=Contraction.questions z O std roots
  have pred:=ofStage (Stage.after (Stage.asked h) (Weight.after_product.reindex (Contraction.test z)))
  refine ⟨P,⟨Contraction.witness_size z,pred⟩,fun F c=>Contraction.complete_plan z F ?_⟩
  let w:=Contraction.Address.w z
  have wd:Prints P.src (fun q=>tally (w q)):=(Contraction.layout z).second.second.first
  apply (c.bits w wd).congr;intro q;apply congrArg (NativeBinary.encode (w q))
  exact (Contraction.actual_count z q).symm

theorem weighted (D:WeightedPaths.Domain α) (M:WeightedPaths.Dimensions D)
    (run_:Stage O (WeightedPaths.file D) (WeightedPaths.output D)):One O D.source (WeightedPaths.complete D):=by
  let P:Problem:=⟨WeightedPaths.Cell D,WeightedPaths.Cell.source D,WeightedPaths.Cell.N D,fun p=>(WeightedPaths.array D p).verdict⟩
  have sz:Prints P.src (fun q=>tally (P.width q)):=(copy P.src).first.then_ ((M.choices.tallyAdd M.precision).reindex WeightedPaths.Cell.a)
  refine ⟨P,⟨sz,ofStage (WeightedPaths.staged D M O std run_)⟩,fun F c=>WeightedPaths.all_words D M ?_⟩
  let w:=fun q:WeightedPaths.Cell D=>D.w q.a
  have wd:Prints P.src (fun q=>tally (w q)):=(copy P.src).first.then_ (M.precision.reindex WeightedPaths.Cell.a)
  apply (c.bits w wd).congr;intro q;apply congrArg (NativeBinary.encode (w q))
  exact (WeightedPaths.count D q).symm

theorem leaf (z:α→Leaf) (ctx:α→Files.Word) (keep:(a:α)→(z a).assignment→Bool)
    (roots:Archived.OriginalComputes (Mask.read_ z))
    (admitted:Prints (LeafSubset.membership z ctx) (fun p=>[LeafSubset.tag z keep p])):
    One O (LeafSubset.source z ctx) (LeafSubset.result z keep):=by
  let s:=LeafSubset.file z ctx;let r:=LeafSubset.raw z ctx
  let test:=fun p:LeafSubset.W z=>LeafSubset.tag z keep p && (Contraction.test z p).array.verdict
  let P:Problem:=⟨LeafSubset.Q z,s,Contraction.Address.N z,test⟩
  let input_:=(copy r).first.second.both (copy r).second
  have actual:=Stage.after (Stage.asked (OneRound.before input_.computes (Contraction.questions z O std roots)))
    (Weight.after_product.reindex (Contraction.test z))
  have membership:Prints r (fun p=>[LeafSubset.tag z keep p]):=(LeafSubset.membership_file z ctx).then_ admitted
  have pred:Stage O r (fun p=>[test p]):=by
    apply (Stage.choose O std membership actual (Stage.ordinary O std (constant r [false]).computes)).congr
    intro i;cases h:LeafSubset.tag z keep i <;>simp only [Function.comp_apply,test,h,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true]
  have wd:Prints s (fun q=>tally (Contraction.Address.w z q)):=(copy s).second.then_ (Contraction.layout z).second.second.first
  refine ⟨P,⟨(copy s).second.then_ (Contraction.witness_size z),ofStage pred⟩,fun F c=>LeafSubset.readout z ctx keep F ?_⟩
  apply (c.bits (Contraction.Address.w z) wd).congr;intro q;apply congrArg (NativeBinary.encode q.w)
  exact (LeafSubset.answer z keep q).symm

end Paper7.NativeValueOracle.Common
#print axioms Paper7.NativeValueOracle.Common.contraction
#print axioms Paper7.NativeValueOracle.Common.weighted
#print axioms Paper7.NativeValueOracle.Common.leaf
