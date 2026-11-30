import Paper7.CircuitFeedbackOriginalShape
import Paper7.QuadraticVerifierPhysicalGateListing

namespace Paper7.CircuitBlocks.Feedback.Search.Raw
open SharedCircuit TruthCNF Boundary NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding
open QuadraticVerifier.RankReduction.Physical.GateQueries
open CircuitLanguages.Preparation.CountCompiler CircuitLanguages.Relativized CircuitLanguages.Relativized.Counter WordSimulation.MultiTape BooleanTree

def bare (p:Graph w g) (o:Fin g) (k h:ℕ):List Bool:=
  let B:=Code.width w g
  source p o ++ (Code.field B k ++ Code.field B h)
def listed (p:Graph w g) (o:Fin g) (k h:ℕ):=Fields.unary w++bare p o k h

theorem listing (p:Graph w g) (o:Fin g) (k h:ℕ):
    let x:=Fields.word (bare p o k h)
    Decoder.At Listings.machine Listings.out x (Fields.word (listed p o k h)) (100*(x.1+w+2)^2):=by
  let xs:=bare p o k h;let x:=Fields.word xs;let B:=Code.width w g;let c:=circuit p o
  let rest:=Code.field B g++(Code.block B c.table++(Code.field B (Code.address c.output)++(Code.field B k++Code.field B h)))
  have spell:xs=Fields.unary B++(Code.field B w++rest):=by simp only [xs,bare,source,QuadraticVerifier.RankReduction.Physical.GateQueries.circuit,Code.write,c,rest,B,Fields.unary,List.append_assoc]
  have room:=Code.room w g;change w+g+2<2^B at room
  obtain ⟨d,path,word⟩:=prefix_read B w xs rest (fun _=>false) (by omega) spell
  obtain ⟨t,ht,stop,zero_,cells⟩:=warmed path
  rw [word] at ht cells
  have len:(Fields.unary w++xs).length=w+1+x.1:=by simp [Fields.unary,x,Fields.word];omega
  have b:B≤x.1:=by change B≤xs.length;rw [spell];simp [Fields.unary]
  have cost:B*(10*w+5+2)≤(x.1+w+2)*(10*(x.1+w+2)+7):=Nat.mul_le_mul (by omega) (by omega)
  rw [len] at ht;change t≤Listings.price B w x.1+(w+1+x.1)+4 at ht;unfold Listings.price WidthReader.price at ht
  exact ⟨t,by nlinarith,stop,zero_,cells⟩

structure Header (m:ℤ→Bool) (N w g B k h:ℕ) (xs:List Bool):Prop where
  length_:N=w+1+xs.length+B+B
  size_:xs.length=g*(6+2*B)+4*B+1
  width:ResidueHeaders.Header m 0 w
  bits:ResidueHeaders.Header m (w+1) B
  gate:view m (w+1+(B+1)+B) B=Code.field B g
  data:view m (w+1) xs.length=xs
  limit:view m (w+1+xs.length) B=Code.field B k
  height:view m (w+1+xs.length+B) B=Code.field B h
  names:w+g≤N

theorem read_header (p:Graph w g) (o:Fin g) (k h:ℕ) (m:ℤ→Bool)
    (old:agree (listed p o k h).length m (memory (listed p o k h))):
    Header m (listed p o k h).length w g (Code.width w g) k h (source p o):=by
  let xs:=source p o;let B:=Code.width w g;let ys:=listed p o k h;let C:=circuit p o
  let tail_:=Code.block B C.table++Code.field B (Code.address C.output)
  let L:List (List Bool):=[Fields.unary w,Fields.unary B,Code.field B w,Code.field B g,tail_,Code.field B k,Code.field B h]
  let bands:List (List Bool):=[Fields.unary w,xs,Code.field B k,Code.field B h]
  have wide:L.flatten=ys:=by simp [L,tail_,ys,listed,bare,source,C,QuadraticVerifier.RankReduction.Physical.GateQueries.circuit,B,Code.write,Fields.unary,List.append_assoc]
  have packing:bands.flatten=ys:=by simp [bands,ys,listed,bare,xs,B]
  have input:view m 0 ys.length=ys:=(view_stable 0 ys.length ys.length _ _ old (by omega)).trans (memory_view _)
  have fine:=ResidueSegments.separated m 0 L (by rw [wide];exact input)
  have blobs:=ResidueSegments.separated m 0 bands (by rw [packing];exact input)
  simp only [L,List.map_cons,List.map_nil,ResidueSegments.parts,List.cons.injEq,and_true,ResidueSegments.unary_length,Code.field_length,Nat.zero_add] at fine
  simp only [bands,List.map_cons,List.map_nil,ResidueSegments.parts,List.cons.injEq,and_true,ResidueSegments.unary_length,Code.field_length,Nat.zero_add] at blobs
  have N:ys.length=w+1+xs.length+B+B:=by simp [ys,listed,bare,ResidueSegments.unary_length,Code.field_length,xs,B];omega
  have S:xs.length=g*(6+2*B)+4*B+1:=Code.size C
  have gt:g≤g*(6+2*B):=Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨N,S,fine.1,fine.2.1,fine.2.2.2.1,blobs.2.1,blobs.2.2.1,blobs.2.2.2,by change w+g≤ys.length;omega⟩

end Paper7.CircuitBlocks.Feedback.Search.Raw
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.listing
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.read_header

