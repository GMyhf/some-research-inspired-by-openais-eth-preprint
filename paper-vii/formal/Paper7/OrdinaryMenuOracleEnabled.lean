import Paper7.NativeValuePublicRounds

/-! Omit every physical query when the input program took an ordinary
or halt transition. On an ask transition the original ordered batch
and its actual reply are passed unchanged to the original suffix. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OraclePost
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation Scratch.Map
variable {α:Type} {L:Files.Word→Bool} {s:α→Files.Word} {value yes:α→Bool}
theorem enabled (p:Post L s (fun x=>[value x])) (flag:Prints s (fun x=>[yes x])):
    Post L s (fun x=>[if yes x then value x else false]):=by
  obtain ⟨reply,⟨q,prep,eq_⟩,back⟩:=p
  let qs:=fun x=>if yes x then q x else []
  let bits:=fun x=>(qs x).map L
  have ask:Prints s (fun x=>records (qs x)):=by
    apply (MaskFile.choose flag (Capped.totalize prep) (constant s [])).congr
    intro x;cases h:yes x <;>simp [qs,h,records]
  refine ⟨bits,⟨qs,ask.computes,fun _=>rfl⟩,?_⟩
  let src:=fun x=>pair (s x) (bits x)
  apply Prints.computes
  apply chooseOn src _ yes ((copy src).first.then_ flag)
  · let V:={x:α//yes x=true}
    have input:Prints (src∘Subtype.val (p:=fun x=>yes x=true)) (fun v:V=>pair (s v.1) (reply v.1)):=by
      apply (copy _).congr
      intro v
      change pair (s v.1) ((if yes v.1 then q v.1 else []).map L)=_
      rw [v.2,if_pos rfl,eq_]
    apply (input.then_ ((Capped.totalize back).reindex Subtype.val)).congr
    intro v;simp [v.2]
  · apply (constant _ [false]).congr
    intro v;simp [v.2]
end Paper7.OrdinaryMenuPublic.OraclePost
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.enabled
