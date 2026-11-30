import Paper7.NativeCRTMergeBinary
import Paper7.AlgebraPermissionExposedSliceFile

namespace Paper7.NativeCRTMergeFile
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def padded (w n:ℕ):List Bool:=(BitStream.low w n []).reverse
def payload (w M X r:ℕ):List Bool:=padded w M++(padded w X++padded w r)
def params (q w:ℕ):Fin 2→ℕ:=![q,w]
def baseT:Term 2:=(Term.var 1).plus ((Term.var 1).plus (.var 1))
def routine:Family 2:=NativeCRTMergeBinary.family baseT (.var 0) (.var 1) (.constant 0)
  (.var 1) ((Term.var 1).plus (.var 1))
def resultT:Term 2:=NativeCRTMergeBinary.fileAt baseT (.var 0) (.var 1)
def source (q w M X r:ℕ):Input:=RawFamily.binarySource (by decide:2≤252) (params q w) (payload w M X r)
def file (w M X:ℕ):List Bool:=padded w M++padded w X

theorem payload_parts (w M X r:ℕ):
    view (memory (payload w M X r)) 0 w=padded w M ∧
      view (memory (payload w M X r)) w w=padded w X ∧
      view (memory (payload w M X r)) (w+w) w=padded w r:=by
  have first_:=view_split (memory (payload w M X r)) 0 (padded w M) (padded w X++padded w r)
    (memory_view (payload w M X r))
  simp only [padded,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero,Nat.zero_add] at first_
  have second_:=view_split (memory (payload w M X r)) w (padded w X) (padded w r) first_.2
  simp only [padded,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero] at second_
  exact ⟨first_.1,second_.1,second_.2⟩

theorem evaluated (q w M X r:ℕ) (wp:0<w) (prime:q.Prime) (unit_:M%q≠0) (rq:r<q)
    (Mpos:0<M) (Xsmall:X<M) (room:M*q<2^w):
    view (rows 0 (memory (payload w M X r)) (routine.rows (params q w)))
      (resultT.eval (params q w)) (2*w)=file w (M*q) (NativeIntegerCRT.merge M X r q):=by
  have raw:=payload_parts w M X r
  have h:=NativeCRTMergeBinary.computed baseT (.var 0) (.var 1) (.constant 0)
    (.var 1) ((Term.var 1).plus (.var 1)) (params q w) (memory (payload w M X r)) M X r
    wp prime unit_ rq Mpos Xsmall room
    (by change 0+w≤w+(w+w);omega) (by change w+w≤w+(w+w);omega)
    (by change (w+w)+w≤w+(w+w);omega) raw.1 raw.2.1 raw.2.2
  exact h.1

theorem source_length (q w M X r:ℕ):(source q w M X r).1=8*(q+4*w+1):=by
  change (RawFamily.file (params q w) (payload w M X r)).length*8=_
  simp only [RawFamily.file,RawFamily.header,payload,padded,List.length_append,
    List.length_replicate,List.length_map,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero,Nat.zero_add]
  change (q+w+(w+(w+w))+1)*8=8*(q+4*w+1)
  ring

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
      ∀q w M X r:ℕ,0<w→ q.Prime→ M%q≠0→ r<q→ 0<M→ X<M→ M*q<2^w→
        Fields.bits (f (source q w M X r))=file w (M*q) (NativeIntegerCRT.merge M X r q):=by
  obtain ⟨D,o,f,A,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide)
    resultT ((Term.var 1).plus (.var 1))
  refine ⟨D,o,f,A,e,run_,?_⟩
  intro q w M X r wp prime unit_ rq Mpos Xsmall room
  have h:=out (params q w) (payload w M X r)
  change Fields.bits (f (source q w M X r))=
    view (rows 0 (memory (payload w M X r)) (routine.rows (params q w))) (resultT.eval (params q w)) (w+w) at h
  rw [←two_mul] at h
  exact h.trans (evaluated q w M X r wp prime unit_ rq Mpos Xsmall room)

theorem original_clock (A e q w M X r:ℕ):
    A*((source q w M X r).1+1)^e≤(A*33^e)*(q+w+1)^e:=by
  rw [source_length]
  have h:8*(q+4*w+1)+1≤33*(q+w+1):=by omega
  calc
    A*(8*(q+4*w+1)+1)^e≤A*(33*(q+w+1))^e:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left h e)
    _=(A*33^e)*(q+w+1)^e:=by rw [mul_pow];ring

end Paper7.NativeCRTMergeFile
#print axioms Paper7.NativeCRTMergeFile.ordinary
