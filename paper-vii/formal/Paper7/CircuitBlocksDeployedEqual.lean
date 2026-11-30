import Paper7.CircuitBlocksDeployedQuery
import Paper7.NativeBinaryMask
/-! Subdivision and copy entries consume the same physical incidence suffix,
test equality and pad the signed reply to its true declared length. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment
open Source BlockEntry NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
abbrev Nonblock:={q:Question//¬q.i.val<q.x.b}

theorem bool_width (w:ℕ) (b:Bool):
    (BitStream.low (w+1) b.toNat []).reverse=List.replicate w false++[b]:=by
  have low:BitStream.low (w+1) b.toNat []=b::List.replicate w false:=by
    cases b <;> rw [BitStream.low] <;> change _::BitStream.low w 0 []=_ <;> rw [low_zero] <;> rfl
  rw [low,List.reverse_cons,List.reverse_replicate]

theorem nonblock_file:Prints (Question.source∘(Subtype.val:Nonblock→Question)) (Question.result∘Subtype.val):=by
  let src:=Question.source∘(Subtype.val:Nonblock→Question)
  have width:Prints src (fun q=>Files.tally q.val.x.w):=(get_parameter 1).reindex Subtype.val
  have zeros:Prints src (fun q=>List.replicate q.val.x.w false):=by
    apply (width.then_ (substitute _ (fun _=>[false]))).congr;intro q
    rw [←List.map_eq_flatMap,List.map_const'];simp only [Files.tally,List.length_replicate]
  have spin:Prints src (fun q=>q.val.spins):=(copy Question.source).second.second.reindex Subtype.val
  obtain ⟨D,o,f,A,e,clk,out⟩:=equality_file
  have inp:Prints src (fun q=>Fields.bits (Fields.word q.val.spins)):=spin.congr (fun _=>(Fields.bits_word _).symm)
  have formed:Prints src (fun q=>[true,false,equality q.val.spins]):=by
    apply inp.raw clk;intro q;exact (congrArg Fields.bits (out _)).trans (Fields.bits_word _)
  have single:Prints src (fun q:Nonblock=>[equality q.val.spins]):=
    (formed.then_ (dropOne (fun _=>true) (fun q:Nonblock=>[false,equality q.val.spins]))).then_ (dropOne (fun _=>false) (fun q:Nonblock=>[equality q.val.spins]))
  apply ((zeros.append single).tag false).congr;intro q
  change false::(List.replicate q.val.x.w false++[equality q.val.spins])=false::(BitStream.low (q.val.x.w+1) _ []).reverse
  rw [Partition.amount_,dif_neg q.property,bool_width]

end Paper7.CircuitBlocks.Boundary.Deployment
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.nonblock_file
