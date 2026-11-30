import Paper7.OrdinaryMenuCountCases
import Paper7.OrdinaryMenuCountFields
import Paper7.NativeValueSpaceSharpCount
import Paper7.NativeValueCountReadout
import Paper7.NativeValuePublicReplies
import Paper7.NativeValuePublicRounds

/-! Execute a printed high-bit reduction on the project's finite oracle
machine. Actual tagged queries are sent on its dedicated physical port.
In the other direction, one full counting reply can be represented by
the standard bit oracle for that same counting function. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.CountCases
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsLeaf WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
open NormalBarrier.QuotientRecovery
open scoped Classical
attribute [local irreducible] Computes Prints

theorem run_table {L : Files.Word→Bool} {F : Input→ℕ} (h : TableReduction L F) :
    Relative L Fields.bits (fun x=>Fields.natField (F x)) := by
  by_cases fixed : ∃b,∀w,L w=b
  · obtain ⟨b,hb⟩:=fixed
    have ordinary : Prints id (fun w=>[L w]) :=
      (constant id [b]).congr (fun w=>congrArg (fun b'=>[b']) (hb w).symm)
    exact Relative.ordinary L (solve h ordinary).computes
  · have attainable (b : Bool) : ∃w,L w=b := by
      by_contra! absent
      apply fixed
      refine ⟨!b,fun w=>?_⟩
      have unequal:=absent w
      cases b <;> cases e:L w <;> simp_all
    let letters : Bool→Files.Word:=fun b=>Classical.choose (attainable b)
    have correct (b : Bool) : L (letters b)=b:=Classical.choose_spec (attainable b)
    obtain ⟨queries,written,finish⟩:=h
    have list_ : Prints Fields.bits (fun x=>FoldFiles.frames ((queries x).map id)):=by
      simpa only [List.map_id] using written
    have run_ : OneRound L Fields.bits (fun x=>(queries x).map L) :=
      ⟨queries,(GlobalLayout.NativeDecode.concat Fields.bits queries id Scratch.Map.record list_
        (as_record (copy id))).computes,fun _=>rfl⟩
    have prefix_:=OneRound.literals letters correct ((copy Fields.bits).both (constant Fields.bits [])).computes
    have both_ : OneRound L Fields.bits (fun x=>Files.pair (Fields.bits x) ((queries x).map L)):=by
      apply (prefix_.append run_).congr
      intro x
      simp only [Files.pair,Counter.Tagged.pairWord,List.append_assoc,List.nil_append]
    exact both_.after finish.computes

theorem count_post {L : Files.Word→Bool} (one : CountingLanguage.OneCount L) :
    Post (CountBits.oracle one.Z) id (fun x=>[L x]) := by
  obtain ⟨V,c,d,same⟩:=one.member
  let q:=fun x=>Fields.word (one.q x)
  let w:=fun x=>SpaceCount.width c d (q x)+1
  let n:=fun x=>one.Z (q x)
  have fit (x) : n x<2^w x := by
    have cap:=Nat.card_le_card_of_injective
      (Subtype.val : {y : Fin (SpaceCount.width c d (q x))→Bool //
        Accepts V.decider (ReductionLanguages.pair (q x) y)}→_) Subtype.val_injective
    rw [Nat.card_fun,show Nat.card Bool=2 from by rw [Nat.card_eq_fintype_card,Fintype.card_bool],Nat.card_fin] at cap
    change ReductionLanguages.paths V c d (q x)≤2^(SpaceCount.width c d (q x)) at cap
    change one.Z (q x)<2^(SpaceCount.width c d (q x)+1)
    rw [same,pow_succ]
    have positive:=Nat.two_pow_pos (SpaceCount.width c d (q x))
    omega
  have raw : Prints id (Fields.bits∘q):=one.prepare.congr (fun x=>(Fields.bits_word (one.q x)).symm)
  have width_ := raw.then_ ((SpaceCount.width_file c d).successor.reindex q)
  have replies : OneRound (CountBits.oracle one.Z) id (fun x=>List.ofFn (CountFields.digits (w x) (n x))):=by
    apply (count_word id q w one.Z raw width_).congr
    intro x
    exact (NativeBinary.encode_cast (w x) (n x)).trans (NativeBinary.low_digits (w x) (n x))
  let s:=fun x=>Files.pair x (List.ofFn (CountFields.digits (w x) (n x)))
  have rawCount : Prints s (fun x=>Fields.natField (n x)) :=
    (copy s).second.then_ (CountFields.canonical w n (fun _=>Nat.succ_pos _) fit)
  exact ⟨_,replies,(((copy s).first.both rawCount).then_ one.after_).computes⟩

theorem count_machine {L : Files.Word→Bool} (one : CountingLanguage.OneCount L) :
    Relative (CountBits.oracle one.Z) id (fun x=>[L x]) := (count_post one).real one.Z

end Paper7.OrdinaryMenuPublic.CountCases
#print axioms Paper7.OrdinaryMenuPublic.CountCases.run_table
#print axioms Paper7.OrdinaryMenuPublic.CountCases.count_machine
