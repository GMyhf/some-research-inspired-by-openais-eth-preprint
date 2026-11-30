import Paper7.NativeValueBinaryIndex

/-! Polynomial ordinary output of the self-delimiting binary count gives
a globally polynomial ordinary machine for the precise count-bit oracle.
Malformed requests reject, and huge legal binary indices read zero. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages CircuitEncoding.Code

def CountFP (F:Input→ℕ):Prop:=Prints Fields.bits (fun x=>Fields.natField (F x))
def CountsInFP:Prop:=∀F:Input→ℕ,ReductionLanguages.SharpP F→CountFP F

namespace RawCount
theorem position (idx:Files.Word) (n:ℕ):let w:=Fields.width n;let bits:=field w n
    (∃i:Fin bits.length,i.rev.val=BinaryIndex.value idx ∧ bits[i.val]=true) ↔ n.testBit (BinaryIndex.value idx)=true:=by
  let w:=Fields.width n;let bits:=field w n;let j:=BinaryIndex.value idx
  have len:bits.length=w:=field_length ..
  have read_ (i:Fin bits.length):bits[i.val]=n.testBit i.rev.val:=by
    let u:Fin w:=i.cast len
    change (List.ofFn (FiniteThreshold.digits w n))[i.val]=_
    rw [List.getElem_ofFn,UniversalGenerator.digits_bit _ _ (Fields.width_pos n)]
    apply congrArg n.testBit;change w-1-i.val=bits.length-(i.val+1);omega
  change (∃i:Fin bits.length,i.rev.val=j ∧ bits[i.val]=true) ↔ n.testBit j=true
  constructor
  · rintro ⟨i,h,r⟩;rw [←h,←read_];exact r
  · intro h
    have fit:j<bits.length:=by
      by_contra skip
      have limit:n<2^j:=(Fields.width_pos n).trans_le (Nat.pow_le_pow_right (by decide:0<2) (by change w≤j;omega))
      rw [Nat.testBit_lt_two_pow limit] at h;contradiction
    let i:Fin bits.length:=⟨j,fit⟩
    refine ⟨i.rev,by rw [Fin.rev_rev],?_⟩;rw [read_,Fin.rev_rev];exact h

theorem bits {F:Input→ℕ} (fp:CountFP F):Prints id (fun q=>[CountBits.oracle F q]):=by
  obtain ⟨r⟩:=reader
  let n:=fun q:Files.Word=>F (Fields.word (r.parts q).2)
  have ready:Prints id (fun q=>Fields.bits (Fields.word (r.parts q).2)):=r.input_.congr (fun q=>(Fields.bits_word _).symm)
  have out:Prints id (fun q=>Fields.natField (n q)):=ready.then_ (fp.reindex (fun q=>Fields.word (r.parts q).2))
  have pack:Prints id (fun q=>pair (field (Fields.width (n q)) (n q)) []):=by
    apply out.congr;intro q;simp only [Fields.natField,Files.pair,Counter.Tagged.pairWord,List.append_nil,field_length]
  let p:=fun q:Files.Word=>((r.parts q).1,field (Fields.width (n q)) (n q))
  have run_:Prints id (fun q=>[(n q).testBit (index_ (r.parts q))]):=by
    apply ((r.fields_.both pack.first).then_ (BinaryIndex.verdict.reindex p)).congr
    intro q;apply congrArg (fun b=>[b]);apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq]
    exact position (r.parts q).1 (n q)
  apply (NativeDfsLeaf.MaskFile.choose r.valid run_ (constant id [false])).congr;intro q
  rw [CountBits.oracle,correct r]
  by_cases valid:q=source (r.parts q)
  · rw [decide_eq_true valid,if_pos rfl,if_pos valid]
  · rw [decide_eq_false valid,if_neg (by decide:false≠true),if_neg valid]

end RawCount
#print axioms Paper7.NativeValueOracle.RawCount.bits
end Paper7.NativeValueOracle
