import Paper7.NativeJetExpression

namespace Paper7.NativeJetExpression
open PermissionWordExpression NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial
def stored (x:E I) (w ell e t:Term k) (key:I→Term k) (dst:Term k):Family k:=
  let S:=NativeJetStore.sizeT w ell e
  let B:=build w ell e t key x (dst.plus S)
  .seq B.code (copyTemplate S B.address dst)

theorem stored_value (x:E I) (w ell e t:Term k) (key:I→Term k) (dst:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    (m:ℤ→Bool) (values:I→AlgebraWord f (w.eval v) (ell.eval v))
    (fit:∀i,(key i).eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤dst.eval v)
    (tablefit:t.eval v+w.eval v*((n+1)*(n+1)*(n+1))≤dst.eval v)
    (data_:∀i,rep f hm degree m ((key i).eval v) (values i))
    (tc:tableHolds m (n+1) (t.eval v) (table (n:=n) f (w.eval v))):
    let out:=rows 0 m ((stored x w ell e t key dst).rows v)
    (∀j:ℕ,j < dst.eval v → out j=m j) ∧ rep f hm degree out (dst.eval v) (x.eval values):=by
  let S:=NativeJetStore.sizeT w ell e
  let B:=build w ell e t key x (dst.plus S)
  let mid:=rows 0 m (B.code.rows v)
  have bs:(dst.plus S).eval v=dst.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1):=by
    simp only [S,Term.plus,Term.eval,Bin.eval,size_value,ed]
  have grown:dst.eval v≤(dst.plus S).eval v:=by rw [bs];omega
  have value:=computed x w ell e t key (dst.plus S) v f hm degree ed m values
    (fun i=>(fit i).trans grown) (tablefit.trans grown) data_ tc
  have pos:dst.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤B.address.eval v:=by
    rw [←bs]
    exact (ordered x w ell e t key (dst.plus S) v).1
  simp only [stored,Family.rows,rows_append,copy_template,size_value,ed]
  exact ⟨fun j hj=>(copy_other _ _ _ j mid (.inl hj)).trans (value.1 j (hj.trans_le grown)),
    NativeJetStore.copied f hm degree mid _ _ _ (Or.inr pos) value.2⟩

end Paper7.NativeJetExpression
#print axioms Paper7.NativeJetExpression.stored_value
