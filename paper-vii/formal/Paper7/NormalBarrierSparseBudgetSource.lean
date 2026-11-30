import Paper7.NormalBarrierLowWeightRawHeader
import Paper7.CircuitFeedbackRawFrame

namespace Paper7.NormalBarrier.SparseBudget
open CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CountCompiler Relativized Relativized.Counter NativeBinary WordSimulation.MultiTape BooleanTree
open QuadraticVerifier.RankReduction.Physical.GateQueries

def bits (t:ℕ):=Code.field (Fields.width t) t
def source (C:Circuit (Fin w)) (t:ℕ):=Code.write C++bits t
def listed (C:Circuit (Fin w)) (t:ℕ):=ExplicitFile.word C++bits t
theorem marks (t:ℕ):(bits t).length=Nat.log 2 t+1:=by simp [bits,Code.field_length,Fields.width,Nat.log2_eq_log_two]

theorem name_file (C:Circuit (Fin w)) (tail:List Bool):
    let x:=Fields.word (Code.write C++tail)
    Decoder.At Listings.machine Listings.out x (Fields.word (ExplicitFile.word C++tail)) (100*(x.1+w+2)^2):=by
  let xs:=Code.write C++tail;let x:=Fields.word xs;let B:=Code.width w C.gates
  let rest:=Code.field B C.gates++(Code.block B C.table++(Code.field B (Code.address C.output)++tail))
  have file:xs=Fields.unary B++(Code.field B w++rest):=by simp only [xs,Code.write,rest,B,Fields.unary,List.append_assoc]
  have room:=Code.room w C.gates;change w+C.gates+2<2^B at room
  obtain ⟨v,path,word⟩:=prefix_read B w xs rest (fun _=>false) (by omega) file
  obtain ⟨t,ht,stop,home,contents⟩:=warmed path
  rw [word] at ht contents
  have len:(Fields.unary w++xs).length=w+1+x.1:=by simp [Fields.unary,x,Fields.word];omega
  have b:B≤x.1:=by change B≤xs.length;rw [file];simp [Fields.unary]
  have steps:B*(10*w+5+2)≤(x.1+w+2)*(10*(x.1+w+2)+7):=Nat.mul_le_mul (by omega) (by omega)
  rw [len] at ht;change t≤Listings.price B w x.1+(w+1+x.1)+4 at ht;unfold Listings.price WidthReader.price at ht
  have out:Fields.unary w++xs=ExplicitFile.word C++tail:=by simp [xs,ExplicitFile.word,List.append_assoc]
  rw [out] at contents;exact ⟨t,by nlinarith,stop,home,contents⟩

structure Data (m:ℤ→Bool) (N w g B k:ℕ) (xs:List Bool):Prop where
  length_:N=w+1+xs.length+(k+1)
  size_:xs.length=g*(6+2*B)+4*B+1
  wires:ResidueHeaders.Header m 0 w
  width:ResidueHeaders.Header m (w+1) B
  gates:view m (w+1+(B+1)+B) B=Code.field B g
  body:view m (w+1) xs.length=xs

theorem data_ (C:Circuit (Fin w)) (t:ℕ) (m:ℤ→Bool) (h:agree (listed C t).length m (memory (listed C t))):
    Data m (listed C t).length w C.gates (Code.width w C.gates) (Nat.log 2 t) (Code.write C):=by
  let B:=Code.width w C.gates;let ls:=listed C t;let tail_:=Code.block B C.table++(Code.field B (Code.address C.output)++bits t)
  let parts:List (List Bool):=[Fields.unary w,Fields.unary B,Code.field B w,Code.field B C.gates,tail_]
  let parts':List (List Bool):=[Fields.unary w,Code.write C,bits t]
  have eq:parts.flatten=ls:=by simp [parts,ls,listed,ExplicitFile.word,Code.write,Fields.unary,tail_,B,List.append_assoc]
  have eq':parts'.flatten=ls:=by simp [parts',ls,listed,ExplicitFile.word,List.append_assoc]
  have original:view m 0 ls.length=ls:=(view_stable 0 ls.length ls.length _ m h (by omega)).trans (memory_view _)
  have segs:=ResidueSegments.separated m 0 parts (by rw [eq];exact original)
  have src:=ResidueSegments.separated m 0 parts' (by rw [eq'];exact original)
  simp only [parts,parts',List.map_cons,List.map_nil,ResidueSegments.parts,List.cons.injEq,and_true,
    ResidueSegments.unary_length,Code.field_length,Nat.zero_add] at segs src
  refine ⟨?_,Code.size C,segs.1,segs.2.1,segs.2.2.2.1,src.2.1⟩
  simp only [listed,ExplicitFile.word,List.length_append,ResidueSegments.unary_length,marks]

end Paper7.NormalBarrier.SparseBudget
#print axioms Paper7.NormalBarrier.SparseBudget.name_file
#print axioms Paper7.NormalBarrier.SparseBudget.data_

