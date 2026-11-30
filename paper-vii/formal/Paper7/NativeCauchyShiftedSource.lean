import Paper7.NativeCauchyBinaryFile

/-! The public probe program accepts a real binary metadata prefix.
The original argument and monic coefficients follow that exact prefix;
all internal table and result addresses are computed from its length. -/
namespace Paper7.NativeCauchyMachine
open NativeBinary NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def shiftedT (w ell n h L center t excluded:Term k):Family k:=
  let e:=n.plus (.constant 1)
  .seq (NativeJetBinaryPower.prepareT w ell n h)
    (probeCode w ell e L center t excluded h
      (NativeJetBinaryPower.tableT w ell e h) (NativeJetBinaryPower.zeroT w ell e h))
def shiftedResult (w ell n h:ℕ):ℕ:=
  NativeJetBinaryPower.zeroBase w ell (n+1) h+2*NativeJetStore.size w ell (n+1)+1
def shiftedResultT (w ell n h:Term k):Term k:=
  bankT w ell (n.plus (.constant 1))
    (NativeJetBinaryPower.zeroT w ell (n.plus (.constant 1)) h) 2

theorem shifted_result (w ell n h:Term k) (v:Fin k→ℕ):
    (shiftedResultT w ell n h).eval v=shiftedResult (w.eval v) (ell.eval v) (n.eval v) (h.eval v):=by
  simp only [shiftedResultT,bankT,firstT,offsetT,NativeJetStore.sizeT,NativeJetBinaryPower.zeroT,
    NativeJetBinaryPower.tableT,NativeJetBinaryPower.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,
    shiftedResult,NativeJetBinaryPower.zeroBase,NativeJetBinaryPower.tableBase,NativeJetBinaryPower.size,NativeJetStore.size]

theorem shifted_source_output (w ell n h L center t excluded:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1)
    (nd:n.eval v=r) {p:ℕ} (C T O:Word p) (power:L.eval v=2^p)
    (cv:center.eval v=C.val) (tv:t.eval v=T.val) (ov:excluded.eval v=O.val)
    (z:AlgebraWord f (w.eval v) (ell.eval v)) (bs:List Bool) (hlen:h.eval v=bs.length):
    let xs:=NativeJetBinaryPower.sourceFile (ell.eval v) (array f hm degree z)
      (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f) bs
    rep f hm degree (rows 0 (NativeBinary.memory xs) ((shiftedT w ell n h L center t excluded).rows v))
      (shiftedResult (w.eval v) (ell.eval v) r bs.length) (probe _ C T O z):=by
  let e:=n.plus (.constant 1)
  let xs:=NativeJetBinaryPower.sourceFile (ell.eval v) (array f hm degree z)
    (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f) bs
  let mid:=rows 0 (NativeBinary.memory xs) (NativeJetBinaryPower.prepare (w.eval v) (ell.eval v) r bs.length)
  have ready:=NativeJetBinaryPower.prepared f hm degree z bs
  have table_eval:(NativeJetBinaryPower.tableT w ell e h).eval v=
      NativeJetBinaryPower.tableBase (w.eval v) (ell.eval v) (r+1) bs.length:=by
    simp only [NativeJetBinaryPower.tableT,NativeJetBinaryPower.sizeT,e,Term.plus,Term.times_value,
      Term.eval,Bin.eval,nd,hlen]
    rfl
  have zero_eval:(NativeJetBinaryPower.zeroT w ell e h).eval v=
      NativeJetBinaryPower.zeroBase (w.eval v) (ell.eval v) (r+1) bs.length:=by
    simp only [NativeJetBinaryPower.zeroT,NativeJetBinaryPower.tableT,NativeJetBinaryPower.sizeT,e,
      Term.plus,Term.times_value,Term.eval,Bin.eval,nd,hlen]
    rfl
  have computed:=probe_value w ell e L center t excluded h
    (NativeJetBinaryPower.tableT w ell e h) (NativeJetBinaryPower.zeroT w ell e h)
    v f hm degree (by change n.eval v+1=r+1;omega) C T O power cv tv ov mid z
    (by
      rw [zero_eval,hlen]
      simp only [NativeJetStore.size,NativeJetBinaryPower.zeroBase,NativeJetBinaryPower.tableBase,NativeJetBinaryPower.size]
      omega)
    (by
      rw [table_eval,zero_eval]
      unfold NativeJetBinaryPower.zeroBase
      omega)
    (by rw [hlen];exact ready.2.1)
    (by rw [table_eval];exact ready.2.2.2)
  dsimp only at computed
  rw [zero_eval] at computed
  dsimp only
  simp only [shiftedT,Family.rows,NativeJetBinaryPower.prepare_rows,rows_append,nd,hlen]
  exact computed.2

#print axioms shifted_source_output
end Paper7.NativeCauchyMachine
