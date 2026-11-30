import Paper7.CircuitLanguageExactWidthTagPrinter
import Paper7.CircuitEncodingLength

/-! Start on the unlisted C1 file, retain the binary-declared width
without scanning its unused inputs, insert ordinary gate tags, run the
real primary-name compressor, then remove the tags of the resulting
ordinary fragment and return its complete fixed-width file. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile
open ReductionLanguages WordSimulation.MultiTape Relativized CircuitEncoding.Code

theorem packet_bound (tag : Bool) (c : CircuitEncoding.Circuit (Fin w)):
    (packet tag c).length≤2*(CircuitEncoding.Code.write c).length:=by
  let B:=CircuitEncoding.Code.width w c.gates
  have h:=size_packet tag c
  change (packet tag c).length=4*B+1+c.gates*(tag.toNat+(6+2*B)) at h
  rw [h,CircuitEncoding.Code.size]
  change 4*B+1+c.gates*(tag.toNat+(6+2*B))≤2*(c.gates*(6+2*B)+4*B+1)
  rw [Nat.mul_add];cases tag <;>simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_one,Nat.mul_zero] <;>nlinarith

set_option maxRecDepth 16384

def compress:=call (call (printer false) (port false) CompactOutput.transducer) (Preparation.slot (port false) CompactOutput.destination) (printer true)
def out:Fin compress.k:=Preparation.slot (Preparation.slot (port false) CompactOutput.destination) (port true)

theorem compact_file:∃K d : ℕ,∀{w : ℕ} (c : CircuitEncoding.Circuit (Fin w)),
    let x:=Fields.word (CircuitEncoding.Code.write c);let z:=Fields.word (CircuitEncoding.Code.write (compressed c))
    Decoder.At compress out x z (K*(x.1+1)^d) ∧ z.1≤K*(x.1+1)^d:=by
  obtain ⟨a,b,add_⟩:=translated false
  obtain ⟨k,j,dense⟩:=CompactOutput.physical
  obtain ⟨u,v,strip⟩:=translated true
  let P:=fun n : ℕ=>n+(a*(n+1)^b+1+k*(2*n+1)^j+1+u*(2*n+1)^v)
  have poly:PolyBound P:=by
    let I:=PolyBound.identity
    let one:=PolyBound.constant 1
    let two:=((PolyBound.constant 2).mul I).add one
    exact I.add ((((((PolyBound.constant a).mul ((I.add one).pow b)).add one).add
      ((PolyBound.constant k).mul (two.pow j))).add one).add ((PolyBound.constant u).mul (two.pow v)))
  obtain ⟨K,d,cap⟩:=poly
  refine ⟨K,d,?_⟩;intro w c
  let x:=Fields.word (CircuitEncoding.Code.write c)
  let y:=Fields.word (Gates.File.write (embed c))
  let z:=Fields.word (Gates.File.write (CompactWords.dense (embed c)))
  let last:=Fields.word (CircuitEncoding.Code.write (compressed c))
  have first:Decoder.At (printer false) (port false) x y (a*(x.1+1)^b):=by
    have run:=add_ c
    dsimp only at run;rw [plain,show (!false)=true from rfl,tagged] at run;exact run
  have ysz:y.1≤2*x.1:=by simpa only [y,x,←tagged] using packet_bound true c
  have zsz:z.1≤2*x.1:=(CompactWords.size_bound (embed c)).trans ysz
  have mid:Decoder.At CompactOutput.transducer CompactOutput.destination y z (k*(2*x.1+1)^j):=by
    obtain ⟨t,ht,rest⟩:=dense (embed c)
    exact ⟨t,ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right ysz 1) _)),rest⟩
  have post:Decoder.At (printer true) (port true) z last (u*(2*x.1+1)^v):=by
    have q:=strip (compressed c)
    dsimp only at q;rw [tagged,retains,show (!true)=false from rfl,plain] at q
    obtain ⟨t,ht,rest⟩:=q
    exact ⟨t,ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right zsz 1) _)),rest⟩
  have both:=Decoder.thenAt (Decoder.thenAt first mid) post
  obtain ⟨t,ht,ok⟩:=both
  exact ⟨⟨t,(ht.trans (Nat.le_add_left _ x.1)).trans (cap x.1),ok⟩,(Decoder.size (Decoder.thenAt (Decoder.thenAt first mid) post)).trans (cap x.1)⟩

theorem exponent (c : CircuitEncoding.Circuit (Fin w)):
    (named c).length≤8*((CircuitEncoding.Code.write c).length+2)/scale (CircuitEncoding.Code.write c).length:=by
  apply (Nat.le_div_iff_mul_le (by unfold scale;omega)).mpr
  exact inverse c.gates _ _ (width c) (paid c)

end Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile.compact_file
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile.exponent
