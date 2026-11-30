import Paper7.DenseIndexedWindows

/-! Every indexed row is read from its actual bit offset in the immutable
creation-time bank. The physical address is shared by all histograms. -/
noncomputable section
namespace Paper7.DenseIndexed
open DenseMarginalFile NativeDfsControl NativeDfsControl.Files MainUniform

theorem bank_word (z : Source) (i : Fin z.count) :
    (z.bank.drop (i.val*z.width)).take z.width=scalar z.width (z.row i) := by
  let f:=Words.expansion z.row
  change ((Words.bank z.width z.count f).drop (i.val*z.width)).take z.width=_
  rw [Words.parts z.width z.count i.val f i.isLt,List.drop_left' (Words.size z.width i.val f),List.take_left' (NativeBinary.encode_length _)]
  exact congrArg (fun t:ℤ=>scalar z.width t) (Words.expanded z.row i)

theorem bank_input (x : Request) (S : x.SideOf) (v : Fin S.vertices) (i : Fin (x.graph.colors^S.arity v)) :
    let source : Source := ⟨x.graph.colors,S.arity v,x.graph.width,x.graph.positive,x.graph.bits,S.value v⟩
    NativeBinary.encode x.r (source_ (S.convert x.r (divided x.graph.width x.inset)) v i)=
      ((((source.bank.drop (i.val*x.graph.width)).take x.graph.width).drop x.inset).take x.r) := by
  let z : Source:=⟨x.graph.colors,S.arity v,x.graph.width,x.graph.positive,x.graph.bits,S.value v⟩
  exact (input_at x S v i).trans (congrArg (fun bits:Files.Word=>(bits.drop x.inset).take x.r) (bank_word z i).symm)

end Paper7.DenseIndexed
#print axioms Paper7.DenseIndexed.bank_input
