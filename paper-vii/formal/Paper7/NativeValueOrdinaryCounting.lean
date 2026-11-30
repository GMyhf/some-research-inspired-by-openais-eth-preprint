import Paper7.NativeValueCountFP
import Paper7.NativeValuePaddedWitness

/-! Replacing O1 with its ordinary binary solver inside an actual outer
witness calculation gives an ordinary #P function. The sole padding
extension is checked bit for bit on the real witness tape. -/
noncomputable section
namespace Paper7.NativeValueOracle.Padding
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
attribute [local irreducible] Computes Prints
set_option maxHeartbeats 1500000

theorem ordinary {α:Type} (s:α→Files.Word) (N:α→ℕ)
    (size_:Prints s (fun a=>tally (N a))) (accept:Var N→Bool)
    (test:Prints (fun v:Var N=>pair (s v.1) (List.ofFn v.2)) (fun v=>[accept v])):
    ∃F:Input→ℕ,ReductionLanguages.SharpP F ∧
      ∀a,F (Fields.word (s a))=Nat.card {y:Fin (N a)→Bool//accept ⟨a,y⟩=true}:=by
  obtain ⟨c,d,fee⟩:=size_.size_bound
  let W:=fun a=>c*((s a).length+1)^d
  have fit (a:α):N a≤W a:=by simpa only [tally,List.length_replicate,W] using fee a
  let E:=fun a=>GlobalParityRandomPadding.split (N a) (W a) (fit a)
  let raw:=fun p:Var W=>pair (s p.1) (List.ofFn p.2)
  let short_:Var W→Var N:=fun p=>⟨p.1,(E p.1 p.2).1⟩
  let rem_:=fun p:Var W=>List.ofFn (E p.1 p.2).2
  let data:=fun p:Var W=>List.ofFn (short_ p).2
  have ps:=copy raw
  have split_:Prints raw (fun p=>pair (data p) (rem_ p)):=by
    have words:=ps.second.congr (fun p=>GlobalParityRandomPadding.split_spells (fit p.1) p.2)
    exact (((ps.first.then_ (size_.reindex Sigma.fst)).both words).then_ (splitAt_ data rem_ (fun p=>tally (N p.1))
      (fun _=>by simp only [tally,List.length_replicate,data,List.length_ofFn,short_])))
  have run_:Prints raw (fun p=>[accept (short_ p)]):=(ps.first.both split_.first).then_ (test.reindex short_)
  have flag:=split_.second.then_ (clean_file rem_)
  let pred:=fun p:Var W=>clean (rem_ p) && accept (short_ p)
  have yes:Prints raw (fun p=>[pred p]):=by
    apply (NativeDfsLeaf.MaskFile.choose flag run_ (constant raw [false])).congr
    intro p;cases h:clean (rem_ p) <;>simp only [pred,h,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true]
  obtain ⟨V,ok⟩:=GlobalParityClockedVerifier.verifier (GlobalParityModulusMenu.printed yes)
  refine ⟨ReductionLanguages.paths V c d,ReductionLanguages.paths_sharp V c d,?_⟩
  intro a;apply Eq.trans ?_ (exact_count (fit a) (fun y=>accept ⟨a,y⟩))
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight;intro y
  have proper:Fields.word (raw ⟨a,y⟩)=ReductionLanguages.pair (Fields.word (s a)) y:=by
    have eq:raw ⟨a,y⟩=Fields.bits (ReductionLanguages.pair (Fields.word (s a)) y):=by
      rw [ShortWitness.original_pair,Fields.bits_word]
    exact (congrArg Fields.word eq).trans (Fields.word_bits _)
  rw [←proper];exact ok ⟨a,y⟩

theorem without_oracle {α:Type} {A:Files.Word→Bool} (answers:Prints id (fun q=>[A q]))
    (s:α→Files.Word) (N:α→ℕ) (measured:Prints s (fun a=>tally (N a)))
    (response:Var N→Files.Word) (accept:Var N→Bool)
    (calls:OneRound A (fun p:Var N=>pair (s p.1) (List.ofFn p.2)) response)
    (last_:Computes response (fun p=>[accept p])):
    ∃F:Input→ℕ,ReductionLanguages.SharpP F ∧
      ∀a,F (Fields.word (s a))=Nat.card {y:Fin (N a)→Bool//accept ⟨a,y⟩=true}:=
  ordinary s N measured accept ((calls.simulated answers).then_ (Capped.totalize last_))

end Paper7.NativeValueOracle.Padding
#print axioms Paper7.NativeValueOracle.Padding.without_oracle
