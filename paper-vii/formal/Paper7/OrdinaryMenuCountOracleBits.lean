import Paper7.OrdinaryMenuCountCases
import Paper7.NativeValueCountFP
import Paper7.NativeValueCommonDispatch

/-! A complete count-bit request with its original length-delimited
binary index is answered from a physically printed nonadaptive menu.
The same decoder handles malformed requests and indices beyond the
returned count's actual width. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.CountCases
open NormalBarrier.QuotientRecovery
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
open CircuitEncoding.Code
attribute [local irreducible] Prints Computes

theorem table_post {L : Files.Word→Bool} {F : Input→ℕ} (h : TableReduction L F) :
    Post L Fields.bits (fun x=>Fields.natField (F x)) := by
  obtain ⟨Q,made,finish⟩ := h
  have listed : Prints Fields.bits (fun x=>FoldFiles.frames ((Q x).map id)) := by
    simpa only [List.map_id] using made
  refine ⟨fun x=>(Q x).map L,⟨Q,?_,fun _=>rfl⟩,finish.computes⟩
  exact (GlobalLayout.NativeDecode.concat Fields.bits Q id Scratch.Map.record listed
    (as_record (copy id))).computes

theorem keep_input {α : Type} {L : Files.Word→Bool} {s out : α→Files.Word}
    (h : Post L s out) : Post L s (fun a=>pair (out a) (s a)) := by
  obtain ⟨r,c,k⟩ := h
  exact ⟨r,c,((Capped.totalize k).both (copy _).first).computes⟩

theorem raw_bits {L : Files.Word→Bool} {F : Input→ℕ} (h : TableReduction L F) :
    Post L id (fun q=>[CountBits.oracle F q]) := by
  obtain ⟨r⟩ := RawCount.reader
  let x := fun q:Files.Word=>Fields.word (r.parts q).2
  let n := fun q:Files.Word=>F (x q)
  have ready : Prints id (Fields.bits∘x) := r.input_.congr (fun q=>(Fields.bits_word _).symm)
  have raw : Post L id (fun q=>Fields.natField (n q)) :=
    Post.before ready (Common.reindex (table_post h) x)
  let saved := fun q:Files.Word=>pair (Fields.natField (n q)) q
  have body : Prints saved (fun q=>pair (field (Fields.width (n q)) (n q)) []) := by
    apply (copy saved).first.congr
    intro q;simp only [Fields.natField,Files.pair,Counter.Tagged.pairWord,List.append_nil,field_length]
  let parts := fun q:Files.Word=>((r.parts q).1,field (Fields.width (n q)) (n q))
  have bit_ : Prints saved (fun q=>[(n q).testBit (RawCount.index_ (r.parts q))]) := by
    apply ((((copy saved).second.then_ r.fields_).both body.first).then_ (BinaryIndex.verdict.reindex parts)).congr
    intro q
    apply congrArg (fun b=>[b]);apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq]
    exact RawCount.position (r.parts q).1 (n q)
  have checked := MaskFile.choose ((copy saved).second.then_ r.valid) bit_ (constant saved [false])
  apply (Post.after (keep_input raw) checked.computes).congr
  intro q
  rw [CountBits.oracle,RawCount.correct r]
  by_cases valid : q=RawCount.source (r.parts q)
  · rw [decide_eq_true valid,if_pos rfl,if_pos valid]
  · rw [decide_eq_false valid,if_neg (by decide : false≠true),if_neg valid]

end Paper7.OrdinaryMenuPublic.CountCases
#print axioms Paper7.OrdinaryMenuPublic.CountCases.table_post
#print axioms Paper7.OrdinaryMenuPublic.CountCases.raw_bits
