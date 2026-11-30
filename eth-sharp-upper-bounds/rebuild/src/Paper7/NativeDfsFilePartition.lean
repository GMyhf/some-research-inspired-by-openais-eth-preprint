import Paper7.NativeDfsComparedFields
/-! Select a bounded file manipulation using its actual returned
control bit. The branch indexing types characterize its valid inputs;
the two fixed printers have already been built before the input arrives. -/
namespace Paper7.NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem partition {α:Type u} {L:Type v} {R:Type w} (src out:α→Word) (mark:α→Bool)
    (flag:Prints src (fun a=>[mark a])) (l:L→α) (r:R→α)
    (left:Prints (src∘l) (out∘l)) (right:Prints (src∘r) (out∘r))
    (cover:∀a,(∃b,a=l b ∧ mark a=false) ∨ ∃b,a=r b ∧ mark a=true):Prints src out:=by
  obtain ⟨D,d,F,A,e,lf,lp⟩:=left;obtain ⟨Q,q,G,B,h,rf,rp⟩:=right
  let a:=fun i=>Fields.bits (F (Fields.word (src i)));let b:=fun i=>Fields.bits (G (Fields.word (src i)))
  have x:Prints src a:=⟨D,d,F,A,e,lf,fun i=>(Fields.word_bits _).symm⟩
  have y:Prints src b:=⟨Q,q,G,B,h,rf,fun i=>(Fields.word_bits _).symm⟩
  apply (NativeDfsLeaf.MaskFile.choose flag y x).congr;intro i;rcases cover i with ⟨j,rfl,no⟩|⟨j,rfl,yes⟩
  · change (if mark (l j) then _ else Fields.bits (F (Fields.word (src (l j)))))=_
    rw [no,if_neg (by decide:false≠true),show F (Fields.word (src (l j)))=Fields.word (out (l j)) from lp j,Fields.bits_word]
  · change (if mark (r j) then Fields.bits (G (Fields.word (src (r j)))) else _)=_
    rw [yes,if_pos rfl,show G (Fields.word (src (r j)))=Fields.word (out (r j)) from rp j,Fields.bits_word]
end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.partition
