import Paper7.NativeBarrierBanks

namespace Paper7.NativeBarrierSource
open NativeBinary NativePackets WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem computed (w ell n count L t:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    {a:ℕ} (positive:0<a) (T:Word (a+1)) (power:L.eval v=2^a) (tv:t.eval v=T.val)
    (ζ:AlgebraWord f (w.eval v) (ell.eval v)) (bs:List Bool) (hlen:bs.length=2*count.eval v):
    let xs:=NativeJetBinaryPower.sourceFile (ell.eval v) (array f hm degree ζ)
      (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f) bs
    rep f hm degree (rows 0 (NativeBinary.memory xs) ((program w ell n count L t).rows v))
      ((result w ell n count).eval v)
      (NativeBarrierCarry.output (2^(count.eval v+1))
        (NativeBarrierCarry.run (count.eval v)
          (fun i=>NativeBarrierFrontend.weights T ζ 0 (count.eval v) (NativeBinary.memory xs) i.val))):=by
  let A:=banks w ell n count
  let e:=n.plus (.constant 1)
  let xs:=NativeJetBinaryPower.sourceFile (ell.eval v) (array f hm degree ζ)
    (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f) bs
  let mid:=rows 0 (NativeBinary.memory xs) (NativeJetBinaryPower.prepare (w.eval v) (ell.eval v) r bs.length)
  have bounds:=fit w ell n count v
  rw [nd] at bounds
  have header:A.source.eval v=bs.length:=bounds.1.trans hlen.symm
  have tableval:A.table.eval v=NativeJetBinaryPower.tableBase (w.eval v) (ell.eval v) (r+1) bs.length:=by
    simp only [A,banks,NativeJetBinaryPower.tableT,NativeJetBinaryPower.sizeT,
      Term.plus,Term.times_value,Term.eval,Bin.eval,nd,NativeJetBinaryPower.tableBase,NativeJetBinaryPower.size,hlen]
  have unitval:A.unit.eval v=NativeJetBinaryPower.unitBase (w.eval v) (ell.eval v) (r+1) bs.length:=by
    simp only [A,banks,NativeJetBinaryPower.tableT,NativeJetBinaryPower.unitT,NativeJetBinaryPower.zeroT,NativeJetBinaryPower.sizeT,
      Term.plus,Term.times_value,Term.eval,Bin.eval,nd,NativeJetBinaryPower.unitBase,NativeJetBinaryPower.zeroBase,
      NativeJetBinaryPower.tableBase,NativeJetBinaryPower.size,hlen]
  have ready:=NativeJetBinaryPower.prepared f hm degree ζ bs
  have arg:rep f hm degree mid (A.source.eval v) ζ:=by rw [header];exact ready.2.1
  have one:rep f hm degree mid (A.unit.eval v) (1:AlgebraWord f (w.eval v) (ell.eval v)):=by rw [unitval];exact ready.2.2.1
  have tc:tableHolds mid (r+1) (A.table.eval v) (table (n:=r) f (w.eval v)):=by rw [tableval];exact ready.2.2.2
  have ed:e.eval v=r+1:=by simp only [e,Term.plus,Term.eval,Bin.eval,nd]
  have done_:=NativeBarrierFrontend.evaluated w ell e L t A.source A.table A.unit (.constant 0) count
    A.kernel A.bits A.data A.power A.states v f hm degree ed positive T power tv mid ζ
    bounds.2.1 bounds.2.2.1 bounds.2.2.2.1
    (by simpa only [Term.eval,Nat.zero_add] using bounds.2.2.2.2.1)
    bounds.2.2.2.2.2.1 bounds.2.2.2.2.2.2.1 bounds.2.2.2.2.2.2.2.1 bounds.2.2.2.2.2.2.2.2 arg one tc
  have same:(fun i:Fin (count.eval v)=>NativeBarrierFrontend.weights T ζ 0 (count.eval v) mid i.val)=
      (fun i:Fin (count.eval v)=>NativeBarrierFrontend.weights T ζ 0 (count.eval v) (NativeBinary.memory xs) i.val):=by
    funext i xy
    have left:mid (i.val:ℕ)=NativeBinary.memory xs (i.val:ℕ):=ready.1 _ (by rw [hlen];have:=i.isLt;omega)
    have right:mid (i.val+count.eval v:ℕ)=NativeBinary.memory xs (i.val+count.eval v:ℕ):=
      ready.1 _ (by rw [hlen];have:=i.isLt;omega)
    simp only [NativeBarrierFrontend.weights,NativeBarrierFrontend.sourceBits,Bool.false_eq_true,if_false,if_true,
      Nat.add_zero,Nat.zero_add,left,right]
  have resultval:(result w ell n count).eval v=A.states.eval v+4*(count.eval v+1)*
      NativeJetStore.size (w.eval v) (ell.eval v) (r+1):=by
    simp only [result,Term.plus,Term.times_value,Term.eval,Bin.eval,NativeJetExpression.size_value,nd]
    rfl
  have printed:(program w ell n count L t).rows v=
      NativeJetBinaryPower.prepare (w.eval v) (ell.eval v) r bs.length++
        (NativeBarrierFrontend.evaluate w ell e L t A.source A.table A.unit (.constant 0) count
          A.kernel A.bits A.data A.power A.states).rows v:=by
    change (NativeJetBinaryPower.prepareT w ell n A.source).rows v++_= _
    rw [NativeJetBinaryPower.prepare_rows,nd,header]
  dsimp only
  rw [printed,rows_append,resultval]
  have answer:=done_.2
  change rep f hm degree _ _ (NativeBarrierCarry.output (2^(count.eval v+1))
    (NativeBarrierCarry.run (count.eval v) (fun i=>NativeBarrierFrontend.weights T ζ 0 (count.eval v) mid i.val))) at answer
  rw [same] at answer
  exact answer

end Paper7.NativeBarrierSource
#print axioms Paper7.NativeBarrierSource.computed
