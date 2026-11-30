import Paper7.NativeValueOuterVerifier
import Paper7.NativeValueMaskEntries
import Paper7.GlobalParityRandomPadding

/-! A measured witness length is implemented with the standard single
polynomial clock. All unused bits are physically checked for zero, so
there is exactly one accepted encoding of every original witness. -/
noncomputable section
namespace Paper7.NativeValueOracle.Padding
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages

def hits (xs:Files.Word):Files.Word:=xs.flatMap (fun b=>if b then [true] else [])
def clean (xs:Files.Word):Bool:=decide ((hits xs).length=0)

theorem clean_file (s:α→Files.Word):Prints s (fun a=>[clean (s a)]):=by
  have p:=substitute s (fun b=>if b then [true] else [])
  apply (p.ifEmpty (constant s [true]) (constant s [false])).congr;intro a
  by_cases good:(hits (s a)).length=0
  · exact (if_pos good).trans (congrArg (fun b=>[b]) (decide_eq_true good).symm)
  · exact (if_neg good).trans (congrArg (fun b=>[b]) (decide_eq_false good).symm)

theorem clean_iff (y:Fin n→Bool):clean (List.ofFn y)=true ↔ y=fun _=>false:=by
  rw [clean,decide_eq_true_eq,List.length_eq_zero_iff,hits,List.flatMap_eq_nil_iff]
  constructor
  · intro h;funext i;have step:=h (y i) (List.mem_ofFn.mpr ⟨i,rfl⟩);cases e:y i <;>simp [e] at step ⊢
  · intro same b hb;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hb;rw [same];rfl

theorem exact_count {m W:ℕ} (fit:m≤W) (b:(Fin m→Bool)→Bool):
    Nat.card {w:Fin W→Bool//(clean (List.ofFn ((GlobalParityRandomPadding.split m W fit w).2)) &&
      b (GlobalParityRandomPadding.split m W fit w).1)=true}=Nat.card {y:Fin m→Bool//b y=true}:=by
  let E:=GlobalParityRandomPadding.split m W fit
  apply Nat.card_congr
  refine ⟨fun w=>⟨(E w.val).1,(Bool.and_eq_true_iff.mp w.property).2⟩,
    fun y=>⟨E.symm (y.val,fun _=>false),?_⟩,?_,?_⟩
  · change (clean (List.ofFn (E (E.symm _)).2) && b (E (E.symm _)).1)=true
    rw [E.apply_symm_apply];exact Bool.and_eq_true_iff.mpr ⟨(clean_iff _).mpr rfl,y.property⟩
  · intro w;apply Subtype.ext;apply E.injective;rw [E.apply_symm_apply]
    exact Prod.ext rfl ((clean_iff _).mp (Bool.and_eq_true_iff.mp w.property).1).symm
  · intro y;apply Subtype.ext;exact congrArg Prod.fst (E.apply_symm_apply _)

abbrev Var (N:α→ℕ):=Σa,(Fin (N a)→Bool)

theorem count {α:Type} (O:Input→ℕ) (std:CountCompiler.IsCount O) (s:α→Files.Word) (N:α→ℕ)
    (measured:Prints s (fun a=>tally (N a))) (ans:Var N→Files.Word) (accept:Var N→Bool)
    (h:OneRound (CountBits.oracle O) (fun a:Var N=>pair (s a.1) (List.ofFn a.2)) ans)
    (tail_:Computes ans (fun a=>[accept a])):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧
      ∀a,F (Fields.word (s a))=Nat.card {y:Fin (N a)→Bool//accept ⟨a,y⟩=true}:=by
  obtain ⟨c,d,bound⟩:=measured.size_bound
  let W:=fun a=>c*((s a).length+1)^d
  have fit (a:α):N a≤W a:=by simpa only [tally,List.length_replicate,W] using bound a
  let E:=fun a=>GlobalParityRandomPadding.split (N a) (W a) (fit a)
  let raw:=fun p:Var W=>pair (s p.1) (List.ofFn p.2)
  let short_:Var W→Var N:=fun p=>⟨p.1,(E p.1 p.2).1⟩
  let rem_:=fun p:Var W=>List.ofFn (E p.1 p.2).2
  let data:=fun p:Var W=>List.ofFn (short_ p).2
  have ps:=copy raw
  have split_:Prints raw (fun p=>pair (data p) (rem_ p)):=by
    have words:=ps.second.congr (fun p=>GlobalParityRandomPadding.split_spells (fit p.1) p.2)
    exact (((ps.first.then_ (measured.reindex Sigma.fst)).both words).then_ (splitAt_ data rem_ (fun p=>tally (N p.1))
      (fun _=>by simp only [tally,List.length_replicate,data,List.length_ofFn,short_])))
  have trueSrc:Prints raw (fun p=>pair (s p.1) (data p)):=ps.first.both split_.first
  have query_:=OneRound.before trueSrc.computes (h.reindex short_)
  have flags:Prints raw (fun p=>[clean (rem_ p)]):=split_.second.then_ (clean_file rem_)
  have whole:=OneRound.left_data O std flags query_
  let response:=fun p:Var W=>pair [clean (rem_ p)] (ans (short_ p))
  let pred:=fun p:Var W=>clean (rem_ p) && accept (short_ p)
  have last_:Computes response (fun p=>[pred p]):=by
    let inputs:=copy response
    have outcome:=Capped.totalize (inputs.second.computes.then_ (tail_.reindex short_))
    apply (NativeDfsLeaf.MaskFile.choose inputs.first outcome (constant response [false])).computes.congr
    intro p;cases eq:clean (rem_ p) <;>simp only [Function.comp_apply,pred,eq,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true]
  have actual:=whole.source_congr (fun p=>by
    change pair (s p.1) (List.ofFn p.2)=Fields.bits (ReductionLanguages.pair (Fields.word (s p.1)) p.2)
    rw [ShortWitness.original_pair,Fields.bits_word])
  obtain ⟨F,member,result⟩:=OneRound.counted (A:=CountBits.oracle O) (fun a=>Fields.word (s a)) c d
    (fun a y=>response ⟨a,y⟩) (fun a y=>pred ⟨a,y⟩) actual last_
  exact ⟨F,member,fun a=>(result a).trans (exact_count (fit a) (fun y=>accept ⟨a,y⟩))⟩

end Paper7.NativeValueOracle.Padding
#print axioms Paper7.NativeValueOracle.Padding.count
