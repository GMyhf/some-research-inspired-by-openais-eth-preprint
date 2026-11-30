import Paper7.NativeOriginalMomentFile

/-! The whole row source lists the one actual row field, exactly N
real column fields, their N original witness bits, and the original
creation-ring payload. Missing physical slots have no record. -/
namespace Paper7.NativeMatrixRow
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision

abbrev natFile:=@NativeMoment.natFile
abbrev boolFile:=@NativeMoment.boolFile

def sourceFile {N:ℕ} (a row:ℕ) (col:Fin N→ℕ) (bits:Fin N→Bool) (payload:List Bool):List Bool:=
  (BitStream.low (a+1) row []).reverse++
    (NativeMoment.indexFile (a+1) N (natFile col)++(NativeMoment.flagFile N (boolFile bits)++payload))

def dataBase (a N:ℕ):ℕ:=(a+1)+N*(a+1)+N

theorem raw {N:ℕ} (a row:ℕ) (col:Fin N→ℕ) (bits:Fin N→Bool) (payload:List Bool):
    let xs:=sourceFile a row col bits payload
    let m:=NativeBinary.memory xs
    xs.length=dataBase a N+payload.length ∧
    view m 0 (a+1)=(BitStream.low (a+1) row []).reverse ∧
    (∀j:Fin N,view m ((a+1)+(a+1)*j.val) (a+1)=(BitStream.low (a+1) (col j) []).reverse) ∧
    (∀j:Fin N,m ((a+1)+N*(a+1)+j.val:ℕ)=bits j) ∧
    view m (dataBase a N) payload.length=payload:=by
  let H:=(BitStream.low (a+1) row []).reverse
  let C:=NativeMoment.indexFile (a+1) N (natFile col)
  let X:=NativeMoment.flagFile N (boolFile bits)
  let xs:=sourceFile a row col bits payload
  let m:=NativeBinary.memory xs
  have lh:H.length=a+1:=by simp only [H,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  have lc:C.length=N*(a+1):=NativeMoment.index_length _ _ _
  have lx:X.length=N:=List.length_ofFn
  have full_:view m 0 (H++(C++(X++payload))).length=H++(C++(X++payload)):=memory_view xs
  obtain ⟨header,rest⟩:=view_split m 0 H (C++(X++payload)) full_
  obtain ⟨columns,rest2⟩:=view_split m (0+H.length) C (X++payload) rest
  obtain ⟨flags,payload_⟩:=view_split m (0+H.length+C.length) X payload rest2
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (H++(C++(X++payload))).length=_
    simp only [List.length_append,lh,lc,lx,dataBase]
    omega
  · simpa only [lh] using header
  · intro j
    have word_:=NativeMoment.blocks_field (a+1) N (a+1) j.val
      (fun q=>(BitStream.low (a+1) (natFile col q) []).reverse)
      (fun _=>by simp only [List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero])
      m j.isLt (by simpa only [Nat.zero_add,lh] using columns)
    simpa only [natFile,NativeMoment.natFile,dif_pos j.isLt] using word_
  · intro j
    have rawbits:view m ((a+1)+N*(a+1)) N=List.ofFn (fun q:Fin N=>boolFile bits q.val):=by
      simpa only [Nat.zero_add,lh,lc,lx] using flags
    have one:=view_field m ((a+1)+N*(a+1)) N (fun q:Fin N=>boolFile bits q.val) rawbits j
    simpa only [boolFile,NativeMoment.boolFile,dif_pos j.isLt] using one
  · simpa only [Nat.zero_add,lh,lc,lx,dataBase] using payload_

#print axioms raw
end Paper7.NativeMatrixRow
