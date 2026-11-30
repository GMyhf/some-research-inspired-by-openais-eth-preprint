import Paper7.PermissionFixedNamedCNF
import Paper7.PermissionFixedOutputField
import Paper7.AlgebraPermissionExposedOriginalCount

/-! Complete standalone signed CNF serialization of a named circuit
and its public prefix, including the actual rounding of its name width. -/
namespace Paper7.PermissionFixedFullRecord
open DefinitionalCNF PermissionRecordChunks PermissionRecordChunkRows PermissionFixedPhaseBytes
open WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeBinary CircuitEncoding
structure Layout (d:ℕ) where
  sourceWidth:Term d
  gates:Term d
  length:Term d
  inputs:Term d
namespace Layout
def fileBytes (T:Layout d):Term d:=((T.gates.times ((Term.constant 6).plus ((Term.constant 2).times T.sourceWidth))).plus ((Term.constant 4).times T.sourceWidth)).plus (.constant 1)
def pins (T:Layout d):Term d:=T.length.minus T.fileBytes
def lastGate (T:Layout d):Term d:=(Term.constant 12).times T.gates
def firstPin (T:Layout d):Term d:=T.lastGate.plus (.constant 1)
def mass (T:Layout d):Term d:=T.firstPin.plus T.pins
def names (T:Layout d):Term d:=T.inputs.plus T.gates
def varCount (T:Layout d):Term d:=T.names.times (T.mass.plus (.constant 1))
def clauses (T:Layout d):Term d:=((((Term.constant 4).times T.gates).plus (.constant 1)).plus T.pins).plus T.varCount
def rounded (T:Layout d):Term d:=(T.varCount.plus T.clauses).plus (.constant 1)
def code (T:Layout d) (B:Term d):Chunk d:=
  .seq (header B T.varCount T.clauses) (.seq (PermissionFixedGateTableFile.code B T.mass T.inputs T.gates T.sourceWidth)
    (.seq (PermissionFixedOutputField.collect B T.mass T.sourceWidth T.gates T.inputs T.lastGate)
      (.seq (PermissionFixedRecordPins.program B T.mass T.pins T.fileBytes T.firstPin) (PermissionFixedRecordCycles.body B T.mass T.names))))
end Layout
def encoded (c:Circuit (Fin w)) (positive:0<w) (bs:List Bool) (small:bs.length≤w):=
  PermissionFixedPhaseCloning.formula (PermissionFixedNamedCNF.core c positive bs small)
structure Matches (T:Layout d) (v:Fin d→ℕ) (c:Circuit (Fin w)) (bs:List Bool):Prop where
  source:T.sourceWidth.eval v=Code.width w c.gates
  gates:T.gates.eval v=c.gates
  size:T.length.eval v=(PermissionFixedRecordBytes.input c bs).length
  inputs:T.inputs.eval v=w
theorem collected (T:Layout d) (B:Term d) (v:Fin d→ℕ) (c:Circuit (Fin w)) (positive:0<w) (bs:List Bool) (small:bs.length≤w)
    (dims:Matches T v c bs) (width:B.eval v=Nat.clog 2 (T.rounded.eval v)):
    let xs:=PermissionFixedRecordBytes.input c bs;Spells (memory xs) xs.length (T.code B) v (PermissionIndexedFile.write (encoded c positive bs small)):=by
  let G:=c.gates;let V:=w+G;let h:=12*G+1+bs.length;let f:=PermissionFixedNamedCNF.core c positive bs small;let p:=encoded c positive bs small
  let xs:=PermissionFixedRecordBytes.input c bs;let m:=memory xs;let bw:=B.eval v
  have old:T.fileBytes.eval v=(Code.write c).length:=by simp only [Layout.fileBytes,Term.plus,Term.eval,Bin.eval,Term.times_value,dims.gates,dims.source,Code.size]
  have pp:T.pins.eval v=bs.length:=by change T.length.eval v-T.fileBytes.eval v=_;rw [old,dims.size];simp [PermissionFixedRecordBytes.input]
  have gg:T.lastGate.eval v=12*G:=by rw [Layout.lastGate,Term.times_value,dims.gates];rfl
  have fi:T.firstPin.eval v=12*G+1:=congrArg (·+1) gg
  have hh:T.mass.eval v=h:=by change T.firstPin.eval v+T.pins.eval v=_;rw [fi,pp]
  have nn:T.names.eval v=V:=by change T.inputs.eval v+T.gates.eval v=_;rw [dims.inputs,dims.gates]
  have vv:T.varCount.eval v=V*(h+1):=by rw [Layout.varCount,Term.times_value,nn];change _*(T.mass.eval v+1)=_;rw [hh]
  have rr:T.clauses.eval v=4*G+1+bs.length+V*(h+1):=by simp only [Layout.clauses,Term.plus,Term.eval,Bin.eval,Term.times_value,dims.gates,pp,vv];rfl
  have fr:PermissionDiagonalOrder.total f=h:=PermissionFixedNamedCNF.mass c positive bs small
  have fv:p.length=T.clauses.eval v:=by rw [rr,show p.length=f.length+(w+G)*(PermissionDiagonalOrder.total f+1) from PermissionFixedPhaseCloning.length_ f,fr,PermissionFixedNamedCNF.rows]
  have rounded:T.varCount.eval v+T.clauses.eval v+1≤2^bw:=by change T.rounded.eval v≤2^B.eval v;rw [width];exact Nat.le_pow_clog (by decide) _
  have nt:T.varCount.eval v<2^B.eval v:=Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right ..)) rounded
  have rt:T.clauses.eval v<2^B.eval v:=Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_left ..)) rounded
  have head_:=heading (raw:=m) (N:=xs.length) B T.varCount T.clauses v nt rt
  have cap:V*(T.mass.eval v+1)≤2^bw:=by rw [hh,←vv];omega
  have gates:=PermissionFixedGateTableFile.original B T.mass T.inputs T.gates T.sourceWidth v c bs positive
    ⟨dims.inputs,dims.gates,dims.source⟩ (by rw [hh];dsimp [h,G];omega) cap
  have output_:=PermissionFixedOutputField.loaded B T.mass T.sourceWidth T.gates T.inputs T.lastGate v c bs
    ⟨dims.source,dims.gates,dims.inputs⟩ (by rw [gg,hh];dsimp [h];omega) cap
  have pins_:=PermissionFixedRecordPins.loaded B T.mass T.pins T.fileBytes T.firstPin v m xs.length bs pp
    (by rw [old];change _≤(Code.write c++bs).length;rw [List.length_append]) (by intro j;rw [old];change memory (Code.write c++bs) _=_;rw [PermissionExposedOriginalCount.appended];exact memory_at bs j)
    (by intro j hj;rw [fi];have jv:j<V:=hj.trans_le (small.trans (Nat.le_add_right w G))
        have upper:=(Nat.mul_le_mul_right (T.mass.eval v+1) jv).trans cap
        change (j+1)*(T.mass.eval v+1)≤2^B.eval v at upper
        rw [hh,Nat.succ_mul] at upper;rw [hh];have step:12*G+1+j+1≤h:=by dsimp [h];omega
        omega)
  have cycles:=PermissionFixedRecordCycles.table m xs.length B T.mass T.names v (by rw [nn];exact cap)
  have result_:=Spells.seq head_ (Spells.seq gates (Spells.seq output_ (Spells.seq pins_ cycles)))
  have names_:V*(h+1)=(w+G)*(PermissionDiagonalOrder.total f+1):=by rw [fr]
  have pointer:PermissionIndexedFile.width ((w+G)*(PermissionDiagonalOrder.total f+1)) p.length=bw:=by rw [PermissionIndexedFile.width,fv,←names_,←vv];exact width.symm
  change Spells _ _ _ _ (PermissionExposedInputFile.header ((w+G)*(PermissionDiagonalOrder.total f+1)) p.length (PermissionIndexedFile.width _ p.length)++PermissionIndexedFile.clauses (PermissionIndexedFile.width _ p.length) p)
  have rest:=PermissionFixedPhaseCycle.bytes f bw
  conv at rest => rhs; rw [fr,show PermissionFixedPhaseBytes.number f=_ from PermissionFixedNamedCNF.numbers c positive bs small]
  rw [pointer,show PermissionIndexedFile.clauses bw p=_ from rest]
  rw [show PermissionExposedInputFile.header ((w+G)*(PermissionDiagonalOrder.total f+1)) p.length bw=PermissionExposedInputFile.header (T.varCount.eval v) (T.clauses.eval v) bw from congrArg₂ (fun n r=>PermissionExposedInputFile.header n r bw) (names_.symm.trans vv.symm) fv]
  have add_ (a b:CNF ℕ):PermissionDiagonalOrder.total (a++b)=PermissionDiagonalOrder.total a+PermissionDiagonalOrder.total b:=by simp [PermissionDiagonalOrder.total]
  simp only [stamp_shift,add_,PermissionFixedGateScan.mass,Nat.zero_add,stamp,show PermissionDiagonalOrder.total [[(Code.address c.output,true)]]=1 from rfl]
  simp only [hh,gg,fi,nn] at result_
  simpa only [rows_,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using result_
#print axioms collected
end Paper7.PermissionFixedFullRecord

