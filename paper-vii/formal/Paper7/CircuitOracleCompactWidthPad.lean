import Paper7.CircuitOracleCircuitRuntime
import Paper7.CircuitLanguagePhysicalOrigin

namespace Paper7.CircuitLanguages.Relativized.CompactPad
open WordSimulation.MultiTape CounterCode CounterCode.Stmt Counter Counter.CountBank Preparation Gates ReductionLanguages

def blankCode:Piece 13:=((CircuitScan.parser.thenDo (.arith (emitUnary 10 false))).thenDo (.write [false]))
def blankMachine:=warm blankCode
def out:Fin blankMachine.k:=Counter.port 13
def src:Fin blankMachine.k:=(0:Fin (TapeCount 13))
def charge (s B w : ℕ):=CircuitScan.readFee s B w+1+(3*w+1)+1+2

theorem blank_run (c : Circuit w) (A : Word→Bool):let s:=(File.write c).length;let B:=CircuitEncoding.Code.width w c.gates
    ∃d,Runs blankCode (Fields.word (File.write c)) A Data.empty d (charge s B w) ∧ d.cursor=0 ∧ d.word=List.replicate (w+1) false:=by
  let s:=(File.write c).length
  let B:=CircuitEncoding.Code.width w c.gates
  let x:=Fields.word (File.write c)
  let st:=bank s w 0 (CountBank.empty [])
  let end_:= {st.set 10 0 with out:=st.out++List.replicate (st.reg 10) false}
  have idx:st.reg 10=w:=rfl
  have emit_:=run_arith x A (0:ℤ) (emitted st 10 false)
  have printed_:Runs (.arith (emitUnary 10 false)) x A (start s w) ⟨0,end_.reg,end_.out⟩ (3*w+1):=by
    rw [←idx];exact emit_
  have first:Runs CircuitScan.parser x A Data.empty (start s w) (CircuitScan.readFee s B w):=CircuitScan.dimensions c A
  let d:Data 13:=⟨0,end_.reg,end_.out⟩
  have last:=run_write [false] x A d
  refine ⟨_,run_join (run_join first printed_) last,rfl,?_⟩
  change (st.out++List.replicate (st.reg 10) false)++[false]=List.replicate (w+1) false
  rw [idx,List.replicate_succ'];rfl

theorem initialized:∃K D : ℕ,∀{w : ℕ} (c : Circuit w),let x:=Fields.word (File.write c)
    ∃t≤K*(x.1+w+1)^D,let S:=run blankMachine.machine (blankMachine.initial x) t
      blankMachine.stopped S ∧ S.head out=0 ∧ S.tape out=RawWriter.sourceCell (Fields.word (List.replicate (w+1) false)) ∧
        S.head src=0 ∧ S.tape src=RawWriter.sourceCell x:=by
  have fee:PolyBound (fun n=>charge n n n+n+1+4):=by
    unfold charge CircuitScan.readFee WidthReader.price
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul
  obtain ⟨K,D,cap⟩:=fee
  refine ⟨K,D,?_⟩;intro w c
  let B:=CircuitEncoding.Code.width w c.gates
  let s:=(File.write c).length
  let x:=Fields.word (File.write c)
  obtain ⟨d,path,origin,word⟩:=blank_run c (fun _=>false)
  obtain ⟨t,ht,i,done,head,tape⟩:=warmed_media path
  rw [word,List.length_replicate] at ht
  have bb:B≤s:=CircuitPad.header_fits c
  have bound:charge s B w+(w+1)+4≤charge (s+w) (s+w) (s+w)+(s+w)+1+4:=by
    have s_:s≤s+w:=by omega
    have w_:w≤s+w:=by omega
    have b_:B≤s+w:=bb.trans s_
    have m:B*(10*w+5+2)≤(s+w)*(10*(s+w)+5+2):=Nat.mul_le_mul b_ (by omega)
    unfold charge CircuitScan.readFee WidthReader.price;omega
  unfold blankMachine
  refine ⟨t,ht.trans (bound.trans (cap (s+w))),done,?_,?_,?_,?_⟩
  · rw [head];simp [out]
  · rw [tape];funext z j
    change outTape d.word.reverse z j=_
    rw [word];exact output_cells _ z j
  · rw [head];change d.cursor=0;exact origin
  · rw [tape];rfl

end Paper7.CircuitLanguages.Relativized.CompactPad
#print axioms Paper7.CircuitLanguages.Relativized.CompactPad.initialized



