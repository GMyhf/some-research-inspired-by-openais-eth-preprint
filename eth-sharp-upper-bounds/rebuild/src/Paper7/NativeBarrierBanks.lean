import Paper7.NativeBarrierEvaluate
import Paper7.NativeJetBinaryPrint

namespace Paper7.NativeBarrierSource
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

structure Banks (k:ℕ) where
  source:Term k
  table:Term k
  unit:Term k
  kernel:Term k
  bits:Term k
  data:Term k
  power:Term k
  states:Term k

def banks (w ell n count:Term k):Banks k:=
  let e:=n.plus (.constant 1)
  let S:=NativeJetStore.sizeT w ell e
  let h:=(Term.constant 2).times count
  let t:=NativeJetBinaryPower.tableT w ell e h
  let u:=NativeJetBinaryPower.unitT w ell e h
  let K:=u.plus S
  let B:=K.plus ((Term.constant 4).times S)
  let D:=B.plus (((Term.constant 2).times count).times S)
  let P:=D.plus (((Term.constant 4).times count).times S)
  let A:=P.plus ((count.plus (.constant 2)).times S)
  ⟨h,t,u,K,B,D,P,A⟩

theorem fit (w ell n count:Term k) (v:Fin k→ℕ):
    let A:=banks w ell n count
    let S:=NativeJetStore.size (w.eval v) (ell.eval v) (n.eval v+1)
    A.source.eval v=2*count.eval v ∧
    A.source.eval v+S≤A.kernel.eval v ∧
    A.table.eval v+w.eval v*((n.eval v+1)*(n.eval v+1)*(n.eval v+1))≤A.kernel.eval v ∧
    A.unit.eval v+S≤A.kernel.eval v ∧
    2*count.eval v≤A.kernel.eval v ∧
    A.kernel.eval v+4*S≤A.bits.eval v ∧
    A.bits.eval v+2*count.eval v*S≤A.data.eval v ∧
    A.data.eval v+4*count.eval v*S≤A.power.eval v ∧
    A.power.eval v+(count.eval v+2)*S≤A.states.eval v:=by
  simp only [banks,NativeJetBinaryPower.tableT,NativeJetBinaryPower.unitT,NativeJetBinaryPower.zeroT,
    NativeJetBinaryPower.sizeT,NativeJetStore.sizeT,NativeJetStore.size,Term.times_value,Term.plus,Term.eval,Bin.eval]
  repeat' constructor
  all_goals omega

def program (w ell n count L t:Term k):Family k:=
  let A:=banks w ell n count
  .seq (NativeJetBinaryPower.prepareT w ell n A.source)
    (NativeBarrierFrontend.evaluate w ell (n.plus (.constant 1)) L t A.source A.table A.unit (.constant 0) count
      A.kernel A.bits A.data A.power A.states)
def result (w ell n count:Term k):Term k:=
  (banks w ell n count).states.plus
    (((Term.constant 4).times (count.plus (.constant 1))).times
      (NativeJetStore.sizeT w ell (n.plus (.constant 1))))

end Paper7.NativeBarrierSource
#print axioms Paper7.NativeBarrierSource.fit
