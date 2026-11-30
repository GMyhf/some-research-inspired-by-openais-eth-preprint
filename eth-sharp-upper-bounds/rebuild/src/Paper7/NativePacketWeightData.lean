import Paper7.NativePacketWeightLayout
import Paper7.NativeBinaryPrefixMemory

/-! The one packet source has the complete original source-powers
prefix, then the original row fields, row bits, choice fields, and
original argument/coefficient payload. Every field is physically present. -/
namespace Paper7.NativePacketWeight
open NativeBinary NativeMoment

def file (a M choiceWidth:ℕ) (front payload:List Bool) (row:ℕ→ℕ) (bits:ℕ→Bool) (pick:ℕ→ℕ):List Bool:=
  front++(indexFile (a+1) M row++(flagFile M bits++(indexFile (choiceWidth+1) M pick++payload)))

theorem raw (a M choiceWidth:ℕ) (front payload:List Bool) (row:ℕ→ℕ) (bits:ℕ→Bool) (pick:ℕ→ℕ):
    let xs:=file a M choiceWidth front payload row bits pick
    let m:=NativeBinary.memory xs
    xs.length=front.length+M*(a+1)+M+M*(choiceWidth+1)+payload.length ∧
    (∀j:ℕ,j<front.length → m j=NativeBinary.memory front j) ∧
    view m 0 front.length=front ∧
    (∀j,j<M → view m (front.length+(a+1)*j) (a+1)=(BitStream.low (a+1) (row j) []).reverse) ∧
    (∀j,j<M → m (front.length+M*(a+1)+j:ℕ)=bits j) ∧
    (∀j,j<M → view m (front.length+M*(a+1)+M+(choiceWidth+1)*j) (choiceWidth+1)=
      (BitStream.low (choiceWidth+1) (pick j) []).reverse) ∧
    view m (front.length+M*(a+1)+M+M*(choiceWidth+1)) payload.length=payload:=by
  let R:=indexFile (a+1) M row
  let B:=flagFile M bits
  let P:=indexFile (choiceWidth+1) M pick
  let xs:=file a M choiceWidth front payload row bits pick
  let m:=NativeBinary.memory xs
  have lr:R.length=M*(a+1):=index_length _ _ _
  have lb:B.length=M:=List.length_ofFn
  have lp:P.length=M*(choiceWidth+1):=index_length _ _ _
  have whole:view m 0 (front++(R++(B++(P++payload)))).length=front++(R++(B++(P++payload))):=memory_view xs
  obtain ⟨f0,f1⟩:=view_split m 0 front (R++(B++(P++payload))) whole
  obtain ⟨r0,r1⟩:=view_split m (0+front.length) R (B++(P++payload)) f1
  obtain ⟨b0,b1⟩:=view_split m (0+front.length+R.length) B (P++payload) r1
  obtain ⟨p0,p1⟩:=view_split m (0+front.length+R.length+B.length) P payload b1
  dsimp only
  refine ⟨?_,?_,f0,?_,?_,?_,?_⟩
  · change (front++(R++(B++(P++payload)))).length=_
    simp only [List.length_append,lr,lb,lp]
    omega
  · intro j hj
    exact prefix_memory front _ j hj
  · intro j hj
    have field_:=blocks_field (a+1) M (0+front.length) j (fun j=>(BitStream.low (a+1) (row j) []).reverse)
      (fun _=>by simp only [List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]) m hj r0
    simpa only [Nat.zero_add] using field_
  · intro j hj
    have field_:view m (front.length+M*(a+1)) M=List.ofFn (fun j:Fin M=>bits j.val):=by
      simpa only [Nat.zero_add,lr,lb] using b0
    exact view_field m _ M _ field_ ⟨j,hj⟩
  · intro j hj
    have field_:=blocks_field (choiceWidth+1) M (0+front.length+R.length+B.length) j
      (fun j=>(BitStream.low (choiceWidth+1) (pick j) []).reverse)
      (fun _=>by simp only [List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]) m hj p0
    simpa only [Nat.zero_add,lr,lb] using field_
  · simpa only [Nat.zero_add,lr,lb,lp] using p1

#print axioms raw
end Paper7.NativePacketWeight
