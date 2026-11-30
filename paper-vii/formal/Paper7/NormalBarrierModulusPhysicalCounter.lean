import Paper7.NormalBarrierModulusPhysicalDegrees
import Paper7.QuadraticVerifierPhysicalReplayCycles

/-! The candidate modulus remains in the original memory word. One iteration
checks the current finite divisor counter at every allowed degree, updates the
persistent rejection flag and advances that same counter with genuine carries. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Counter
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis RankReduction.Tape
open RankReduction.Physical RankReduction.Physical.Walsh
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def vars (n h:ℕ):Fin 2→ℕ:=![n,h]
def n:Term 2:=.var 0
def h:Term 2:=.var 1
def poly:Term 2:=.constant 2
def ms:Term 2:=poly.plus n
def base:Term 2:=ms.plus h
def finalFlag:Term 2:=blockAt n h base h
def limit:Term 2:=finalFlag.plus (.constant 1)
def loadFlag:Family 2:=gateTemplate (.constant 1) (.constant 1) base (fun b _=>b)
def commit:Family 2:=gateTemplate finalFlag finalFlag (.constant 1) (fun b _=>b)
def update:Family 2:=.seq loadFlag (.seq (degrees n h poly ms base) commit)
def step:Family 2:=.seq update (advanceMask h ms limit)

structure Frame (p:Row N) (H j:ℕ) (m:ℤ→Bool):Prop where
  coeff:Encodes m 2 p
  seed:∀i:Fin H,m (2+N+i.val:ℕ)=j.testBit i.val
  reject:m 1=across p H j

theorem advanced (p:Row N) (H j:ℕ) (m:ℤ→Bool) (old:Frame p H j m) (small:j<2^H):
    let v:=vars N H;let out:=rows 0 m (step.rows v)
    Frame p H (j+1) out ∧ out 0=decide (j+1=2^H):=by
  let v:=vars N H;let b:=2+N+H
  let m1:=rows 0 m (loadFlag.rows v)
  let m2:=rows 0 m1 ((degrees n h poly ms base).rows v)
  let m3:=rows 0 m2 (commit.rows v)
  have N':n.eval v=N:=rfl;have H':h.eval v=H:=rfl;have ms_:ms.eval v=2+N:=rfl;have base_:base.eval v=b:=rfl
  have last:finalFlag.eval v=b+stepCost N H*H:=by unfold finalFlag;rw [block_at,N',H',base_]
  have room:b<limit.eval v:=by change b<finalFlag.eval v+1;rw [last];omega
  have end_:b≤finalFlag.eval v:=last.symm ▸ Nat.le_add_right ..
  have kept {i:ℕ} (lt:i<b):m1 i=m i:=by unfold m1 loadFlag;rw [LowWeight.Physical.oneGate,base_,if_neg (Nat.ne_of_lt lt)]
  have seeded:m1 b=m 1:=by unfold m1 loadFlag;rw [LowWeight.Physical.oneGate,base_,if_pos rfl];rfl
  have input:Encodes m1 (poly.eval v) p:=by intro i;exact (kept (show 2+i.val<b by have z:=i.isLt;dsimp only [b];omega)).trans (old.coeff i)
  have counter_:∀i<h.eval v,m1 (ms.eval v+i:ℕ)=j.testBit i:=by
    intro i hi;change i<H at hi;rw [ms_,kept (by dsimp only [b];omega)];exact old.seed ⟨i,hi⟩
  have visit:=all_degrees n h poly ms base v m1 p j N' (by change 2+N≤2+N+H ∧ 2+N+H≤2+N+H;omega) input counter_
  have lastBit:m2 (finalFlag.eval v)=(m 1 || degreePrefix p j H):=by
    have equal:m2 ((blockAt n h base h).eval v)=(m1 (base.eval v) || degreePrefix p j (h.eval v)):=visit.2
    rw [base_,seeded,H'] at equal;exact equal
  have archive (i:ℕ) (lt:i<b):m2 i=m i:=(visit.1 i lt).trans (kept lt)
  have acc:m3 1=across p H (j+1):=by
    apply (LowWeight.Physical.oneGate finalFlag finalFlag (.constant 1) (fun b _=>b) v m2 1).trans
    change (if (1:ℕ)=1 then m2 (finalFlag.eval v) else m2 1)=_
    rw [if_pos rfl,lastBit,old.reject,across_succ]
  have saved (i:ℕ) (lt:i<b) (ne:i≠1):m3 i=m i:=by
    apply (LowWeight.Physical.oneGate finalFlag finalFlag (.constant 1) (fun b _=>b) v m2 i).trans
    change (if i=1 then _ else m2 i)=_;rw [if_neg ne];exact archive i lt
  have mask:Mask m3 (limit.eval v) (ms.eval v) (character H j):=by
    intro i;rw [ms_,character_bit];have l:2+N+i.val<b:=by dsimp only [b];have z:=i.isLt;omega
    exact ⟨l.trans room,(saved _ l (by omega)).trans (old.seed i)⟩
  have tick:=incremented h ms limit v m3 H j H' small (by change 0<2+N;omega) (by rw [ms_];exact room.le) mask
  simp only [step,update,Family.rows,rows_append]
  refine ⟨⟨?_,?_,?_⟩,tick.1⟩
  · intro i;have lt:2+i.val<2+N:=Nat.add_lt_add_left i.isLt _
    have high:2+i.val<b:=by dsimp only [b];omega
    exact (tick.2.2 _ (high.trans room) (by omega) (Or.inl (ms_.symm ▸ lt))).trans ((saved _ high (by omega)).trans (old.coeff i))
  · intro i;exact (tick.2.1 i).2.trans (character_bit ..)
  · exact (tick.2.2 1 (by dsimp only [b] at room;omega) (by decide) (Or.inl (by rw [ms_];omega))).trans acc

end Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Counter
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Counter.advanced

