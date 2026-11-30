import Paper7.NormalBarrierLowWeightAdvance
import Paper7.NormalBarrierLowWeightCircuit

namespace Paper7.NormalBarrier.LowWeight.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open CircuitEncoding NativeBinary

def maskAt (S:Term k):=(.constant 2:Term k).plus S
def merge (N:Term k):Family k:=gateTemplate (.constant 1) (maskAt N) (.constant 1) (· || ·)
def finishRound (b W:Term k):Family k:=gateTemplate (flag b W) (flag b W) (.constant 0) (fun x _=>x)
def round (S W D:Term k):Family k:=
  let n:=S.plus W;let b:=maskAt S
  .seq (consult n) (.seq (merge n) (.seq (advance b W D) (finishRound b W)))

theorem oneGate (a b c:Term k) (f:Bool→Bool→Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (j:ℕ):
    rows 0 m ((gateTemplate a b c f).rows v) j=
      if j=c.eval v then f (m (a.eval v)) (m (b.eval v)) else m j:=by
  change writeRow 0 m (gate (a.eval v) (b.eval v) (c.eval v) f) j=_
  rw [NativeBinary.gate_value];simp only [Nat.cast_inj]

def CodeReady (C:Circuit (Fin w)) (m:ℤ→Bool):Prop:=∀i<(sourceFile C).length,m (2+i:ℕ)=bit (sourceFile C) i
def MaskReady (C:Circuit (Fin w)) (m:ℤ→Bool) (xs:List Bool):Prop:=∀i<w,m (2+(sourceFile C).length+i:ℕ)=bit xs i

theorem ran (S W D:Term k) (v:Fin k→ℕ) (C:Circuit (Fin w)) (m:ℤ→Bool) (xs:List Bool)
    (s_:S.eval v=(sourceFile C).length) (w_:W.eval v=w) (len:xs.length=w) (src:CodeReady C m) (mask:MaskReady C m xs):
    let out:=rows 0 m ((round S W D).rows v);let d:=D.eval v
    CodeReady C out ∧ MaskReady C out (target d xs) ∧ out 1=(m 1 || C.eval (inputs w xs)) ∧
      out 0=!(successor d xs).isSome:=by
  let N:=S.plus W;let b:=maskAt S
  let first_:=rows 0 m ((consult N).rows v);let second:=rows 0 first_ ((merge N).rows v)
  let third:=rows 0 second ((advance b W D).rows v)
  have L:N.eval v=(sourceFile C).length+w:=by change S.eval v+W.eval v=_;rw [s_,w_]
  have B:b.eval v=2+(sourceFile C).length:=by change 2+S.eval v=_;rw [s_]
  obtain ⟨ans,kept⟩:=checked N v m C xs len L src mask
  change agree (2+N.eval v) first_ m at kept
  have ans_:first_ ((maskAt N).eval v)=C.eval (inputs w xs):=ans
  have merge_ (j:ℕ):second j=(if j=1 then (first_ 1 || first_ ((maskAt N).eval v)) else first_ j):=oneGate .. 
  have v1:second 1=(m 1 || C.eval (inputs w xs)):=by
    have h:=merge_ 1
    have k1:first_ 1=m 1:=kept 1 (by omega)
    simpa only [Nat.cast_one,if_pos rfl,ans_,k1] using h
  have code_ (j:ℕ) (hj:j<(sourceFile C).length):
      second (2+j:ℕ)=bit (sourceFile C) j:=by rw [merge_,if_neg (by omega),kept (2+j) (by omega),src j hj]
  have current (i:ℕ) (hi:i<W.eval v):second (b.eval v+i:ℕ)=bit xs i:=by
    rw [B,merge_,if_neg (by omega),kept (2+(sourceFile C).length+i) (by omega),mask i (w_ ▸ hi)]
  obtain ⟨same,digits,stop⟩:=advanced b W D v second xs (w_.trans len.symm) current
  change agree (b.eval v) third second at same
  change third ((flag b W).eval v)=_ at stop
  have end_ (j:ℕ):rows 0 third ((finishRound b W).rows v) j =
      if j=0 then third ((flag b W).eval v) else third j:=oneGate ..
  simp only [round,Family.rows,rows_append]
  refine ⟨fun i hi=>?_,fun i hi=>?_,?_,?_⟩
  · rw [end_,if_neg (by omega),same (2+i) (by rw [B];omega),code_ i hi]
  · rw [end_,if_neg (by omega),←B];exact digits i (w_ ▸ hi)
  · have h:=end_ 1
    have k1:third 1=second 1:=same 1 (by rw [B];omega)
    simpa only [Nat.cast_one,if_neg (by decide:1≠0),k1,v1] using h
  · simpa only [Nat.cast_zero,if_pos rfl,stop] using end_ 0

end Paper7.NormalBarrier.LowWeight.Physical
#print axioms Paper7.NormalBarrier.LowWeight.Physical.ran

