import Paper7.GlobalParityCompactMenu
import Paper7.GlobalParityCompactDecoder

/-! The same fixed verifier reads every original circuit and exactly
its n private bits. Ambiguity one uses only total parity. With n+1
actual positive-child requests, ambiguity two yields the exact
binary count and ambiguity three yields the SAT decision. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open NativeDfsControl NativeDfsControl.Files QuadraticVerifier.RankReduction.Tape
open CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
structure Named where
  n:ℕ
  program:Circuit (Fin n)
  positive:0<n
def Named.public_ (q:Named):=ExplicitFile.word q.program
def Named.asExplicit (q:Named):Explicit:=⟨q.n,2,q.program,q.positive,le_rfl⟩
def Named.count (q:Named):=q.asExplicit.count
def Named.asCompact (q:Named):Compact:=⟨Fields.word q.public_,q.n,q.positive⟩
theorem named_source:Prints Named.public_ (fun q=>q.asCompact.file):=by
  have n_:Prints Named.public_ (fun q=>tally q.n):=explicit_n.reindex Named.asExplicit
  apply (n_.both (copy Named.public_)).congr;intro q
  change _=Files.pair (tally q.n) (Fields.bits (Fields.word q.public_));rw [Fields.bits_word]
abbrev Ambiguous (k:ℕ):={q:Named//q.count≤k}
theorem optimal_menu:∃file:Probe→Input,∃b:(q:Named)→Fin (q.n+1)→Bool,
    (∀(q:Named) j,leastBit (file (compactProbe q.asCompact j)) (b q j)) ∧
    Computes Named.public_ (fun q=>Fields.bits (file (compactProbe q.asCompact 0))) ∧
    (∀q:Ambiguous 1,b q.val 0=decide (q.val.count=1)) ∧
    Computes Named.public_ (fun q=>NativeDfsBatch.collected (compactPart file q.asCompact) (q.n+1)) ∧
    Prints (fun q:Ambiguous 2=>List.ofFn (b q.val)) (fun q=>NativeJetBinaryPower.binary q.val.count) ∧
    Prints (fun q:Ambiguous 3=>List.ofFn (b q.val)) (fun q=>[decide (0<q.val.count)]):=by
  obtain ⟨V,fixed_⟩:=ExplicitFile.fixed_verifier true
  have count_ (q:Named):card_ V q.asCompact=q.count:=explicit_count V fixed_ q.asExplicit
  obtain ⟨f,valid,one,all_⟩:=small_queries V
  let b:=fun (q:Named) (j:Fin (q.n+1))=>bit (reading V q.asCompact j)
  refine ⟨f,b,fun q j=>valid q.asCompact j,named_source.computes.then_ (one.reindex Named.asCompact),?_,
    named_source.computes.then_ (all_.reindex Named.asCompact),?_,?_⟩
  · intro q;apply Bool.eq_iff_iff.mpr
    change decide (_=1)=true↔decide (_=1)=true
    simp only [decide_eq_true_eq]
    rw [←count_];exact exact_one V q.val.asCompact (by rw [count_];exact q.property)
  · obtain ⟨r,_⟩:=compact_decoder (fun q:Ambiguous 2=>q.val.n) (fun q=>reading V q.val.asCompact)
    apply r.congr;intro q;apply congrArg NativeJetBinaryPower.binary
    exact ((exact_small V _).1 (by rw [count_];exact q.property)).trans (count_ _)
  · obtain ⟨_,r⟩:=compact_decoder (fun q:Ambiguous 3=>q.val.n) (fun q=>reading V q.val.asCompact)
    apply r.congr;intro q;let x:=GlobalParitySmallSupport.decode (reading V q.val.asCompact)
    have correct:x≠0 ↔ 0<q.val.count:=((exact_small V q.val.asCompact).2 (by rw [count_];exact q.property)).trans (by rw [count_])
    by_cases h:x≠0
    · have pos:=correct.mp h;change [decide (x≠0)]=_;simp [h,pos]
    · have nz:=mt correct.mpr h;change [decide (x≠0)]=_;simp [h,nz]
#print axioms optimal_menu
end Paper7.GlobalParityMoment
end
