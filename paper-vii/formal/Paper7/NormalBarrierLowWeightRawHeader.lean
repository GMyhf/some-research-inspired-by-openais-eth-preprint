import Paper7.NormalBarrierLowWeightCircuit
import Paper7.QuadraticVerifierPhysicalGateListing
import Paper7.CircuitBlocksBoundaryRawHeaders

namespace Paper7.NormalBarrier.LowWeight.Physical.Raw
open CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CountCompiler Relativized Relativized.Counter WordSimulation.MultiTape BooleanTree
open QuadraticVerifier.RankReduction.Physical.GateQueries

def bare (C:Circuit (Fin w)) (d:ℕ):=Code.write C++Code.field (Code.width w C.gates) d
def named (C:Circuit (Fin w)) (d:ℕ):=ExplicitFile.word C++Code.field (Code.width w C.gates) d
def cost (C:Circuit (Fin w)):=w+(Code.write C).length

theorem named_size (C:Circuit (Fin w)) (d:ℕ):
    (named C d).length=(ExplicitFile.word C).length+Code.width w C.gates:=by simp [named,Code.field_length]
theorem bounded (C:Circuit (Fin w)) (d:ℕ) (hd:d≤w):
    (bare C d).length+w+2≤4*(cost C+1) ∧ (named C d).length+1≤4*(cost C+1) ∧
    (sourceFile C).length≤4*(cost C+1) ∧ w≤4*(cost C+1) ∧ d≤4*(cost C+1):=by
  let B:=Code.width w C.gates;let s:=(Code.write C).length;let q:=(ExplicitFile.word C).length
  have size_:s=C.gates*(6+2*B)+4*B+1:=Code.size C
  have S:cost C=w+s:=rfl
  have input:(bare C d).length=s+B:=by simp [bare,s,B,Code.field_length]
  have shape:q=w+1+s:=by simp [q,ExplicitFile.word,ResidueSegments.unary_length,s]
  have pieces:(named C d).length=q+B:=named_size ..
  have rc:(sourceFile C).length=q+1+q:=by simp [sourceFile,ResidueSegments.bytes,ResidueSegments.unary_length,q]
  omega

theorem listing (C:Circuit (Fin w)) (d:ℕ):
    let x:=Fields.word (bare C d)
    Decoder.At Listings.machine Listings.out x (Fields.word (named C d)) (100*(x.1+w+2)^2):=by
  let xs:=bare C d;let x:=Fields.word xs;let B:=Code.width w C.gates
  let tail_:=Code.field B C.gates++(Code.block B C.table++(Code.field B (Code.address C.output)++Code.field B d))
  have file:xs=Fields.unary B++(Code.field B w++tail_):=by
    simp only [xs,bare,Code.write,tail_,B,Fields.unary,List.append_assoc]
  have room:=Code.room w C.gates;change w+C.gates+2<2^B at room
  obtain ⟨v,path,word⟩:=prefix_read B w xs tail_ (fun _=>false) (by omega) file
  obtain ⟨t,ht,stop,home,contents⟩:=warmed path
  rw [word] at ht contents
  have len:(Fields.unary w++xs).length=w+1+x.1:=by simp [Fields.unary,x,Fields.word];omega
  have b:B≤x.1:=by change B≤xs.length;rw [file];simp [Fields.unary]
  have steps:B*(10*w+5+2)≤(x.1+w+2)*(10*(x.1+w+2)+7):=Nat.mul_le_mul (by omega) (by omega)
  rw [len] at ht;change t≤Listings.price B w x.1+(w+1+x.1)+4 at ht;unfold Listings.price WidthReader.price at ht
  have out:Fields.unary w++xs=named C d:=by simp [xs,bare,named,ExplicitFile.word,List.append_assoc]
  rw [out] at contents
  exact ⟨t,by nlinarith,stop,home,contents⟩

structure Header (m:ℤ→Bool) (N w B d:ℕ) (q:List Bool):Prop where
  size_:N=q.length+B
  bound:w+1+B≤q.length
  wires:ResidueHeaders.Header m 0 w
  width:ResidueHeaders.Header m (w+1) B
  code:view m 0 q.length=q
  degree:view m q.length B=Code.field B d

theorem measured (C:Circuit (Fin w)) (d:ℕ) (m:ℤ→Bool)
    (old:agree (named C d).length m (memory (named C d))):
    Header m (named C d).length w (Code.width w C.gates) d (ExplicitFile.word C):=by
  let B:=Code.width w C.gates;let q:=ExplicitFile.word C;let xs:=named C d
  let tail_:=Code.field B w++(Code.field B C.gates++(Code.block B C.table++Code.field B (Code.address C.output)))
  have joined:Fields.unary w++(Fields.unary B++tail_)=q:=by
    simp only [q,tail_,ExplicitFile.word,Code.write,B,Fields.unary,List.append_assoc]
  have entire:view m 0 xs.length=xs:=(view_stable 0 xs.length xs.length _ m old (by omega)).trans (memory_view _)
  obtain ⟨file,degree⟩:=view_split m 0 q (Code.field B d) entire
  have bands: [Fields.unary w,Fields.unary B,tail_].flatten=q:=by simpa using joined
  have both:=ResidueSegments.separated m 0 [Fields.unary w,Fields.unary B,tail_] (by rw [bands];exact file)
  simp only [List.map_cons,List.map_nil,List.cons.injEq,ResidueSegments.unary_length,ResidueSegments.parts,and_true,Nat.zero_add] at both
  have room:w+1+B≤q.length:=by rw [←joined];simp only [List.length_append,ResidueSegments.unary_length];omega
  rw [Nat.zero_add,Code.field_length] at degree
  exact ⟨named_size C d,room,both.1,both.2.1,file,degree⟩

end Paper7.NormalBarrier.LowWeight.Physical.Raw
#print axioms Paper7.NormalBarrier.LowWeight.Physical.Raw.listing
#print axioms Paper7.NormalBarrier.LowWeight.Physical.Raw.measured

