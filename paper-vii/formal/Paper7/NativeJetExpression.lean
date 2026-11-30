import Paper7.NativeJetExpressionOp

/-! A fixed expression over the actual coefficient order compiles to
one physical array program. Intermediate arrays and the source table
are preserved through their last use; scratch may contain arbitrary bits. -/
namespace Paper7.NativeJetExpression
open PermissionWordExpression NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def build (w ell e t:Term k) (key:I→Term k):E I→Term k→PermissionWordExpression.Block k
  | .input i,b=>
    let S:=NativeJetStore.sizeT w ell e
    ⟨copyTemplate S (key i) b,b,b.plus S⟩
  | .gate op x y,b=>
    let l:=build w ell e t key x b
    let r:=build w ell e t key y l.stop
    ⟨.seq (.seq l.code r.code) (operation op w ell e l.address r.address t r.stop),
      r.stop,r.stop.plus (NativeJetStore.sizeT w ell e)⟩

theorem size_value (w ell e:Term k) (v:Fin k→ℕ):
    (NativeJetStore.sizeT w ell e).eval v=NativeJetStore.size (w.eval v) (ell.eval v) (e.eval v):=by
  simp only [NativeJetStore.sizeT,NativeJetStore.size,Term.times_value]

theorem ordered (x:E I) (w ell e t:Term k) (key:I→Term k) (base:Term k) (v:Fin k→ℕ):
    let B:=build w ell e t key x base
    base.eval v≤B.address.eval v ∧
      B.address.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (e.eval v)≤B.stop.eval v:=by
  induction x generalizing base with
  | input i=>simp only [build,Term.plus,Term.eval,Bin.eval,size_value];exact ⟨le_rfl,le_rfl⟩
  | gate op x y hx hy=>
    have a:=hx base
    have b:=hy (build w ell e t key x base).stop
    simp only [build,Term.plus,Term.eval,Bin.eval,size_value]
    exact ⟨by omega,le_rfl⟩

theorem computed (x:E I) (w ell e t:Term k) (key:I→Term k) (base:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    (m:ℤ→Bool) (values:I→AlgebraWord f (w.eval v) (ell.eval v))
    (fit:∀i,(key i).eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤base.eval v)
    (tablefit:t.eval v+w.eval v*((n+1)*(n+1)*(n+1))≤base.eval v)
    (data_:∀i,rep f hm degree m ((key i).eval v) (values i))
    (tc:tableHolds m (n+1) (t.eval v) (table (n:=n) f (w.eval v))):
    let B:=build w ell e t key x base
    let out:=rows 0 m (B.code.rows v)
    (∀j:ℕ,j < base.eval v → out j=m j) ∧ rep f hm degree out (B.address.eval v) (x.eval values):=by
  induction x generalizing base m with
  | input i=>
    simp only [build,copy_template,size_value,ed,E.eval]
    exact ⟨fun j hj=>copy_other _ _ _ j m (.inl hj),
      NativeJetStore.copied f hm degree m _ _ _ (Or.inl (fit i)) (data_ i)⟩
  | gate op x y hx hy=>
    let l:=build w ell e t key x base
    let r:=build w ell e t key y l.stop
    let mid:=rows 0 m (l.code.rows v)
    let after:=rows 0 mid (r.code.rows v)
    have a:=ordered x w ell e t key base v
    have b:=ordered y w ell e t key l.stop v
    change base.eval v≤l.address.eval v ∧
      l.address.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (e.eval v)≤l.stop.eval v at a
    change l.stop.eval v≤r.address.eval v ∧
      r.address.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (e.eval v)≤r.stop.eval v at b
    rw [ed] at a b
    have first:=hx base m fit tablefit data_ tc
    have edge:base.eval v≤l.stop.eval v:=by omega
    have upper:l.stop.eval v≤r.stop.eval v:=by omega
    have second:=hy l.stop mid (fun i=>(fit i).trans edge) (tablefit.trans edge)
      (fun i=>unchanged f hm degree (values i) first.1 (fit i) (data_ i))
      (table_keep _ m mid first.1 tablefit tc)
    have lx:rep f hm degree after (l.address.eval v) (x.eval values):=
      unchanged f hm degree _ second.1 a.2 first.2
    have table_:tableHolds after (n+1) (t.eval v) (table (n:=n) f (w.eval v)):=
      table_keep _ mid after second.1 (tablefit.trans edge) (table_keep _ m mid first.1 tablefit tc)
    have last:=operated op w ell e l.address r.address t r.stop v f hm degree ed after
      (x.eval values) (y.eval values) ⟨a.2.trans upper,b.2,(tablefit.trans edge).trans upper⟩ lx second.2 table_
    simp only [build,Family.rows,rows_append,E.eval]
    exact ⟨fun j hj=>(last.1 j ((hj.trans_le edge).trans_le upper)).trans
      ((second.1 j (hj.trans_le edge)).trans (first.1 j hj)),last.2⟩

end Paper7.NativeJetExpression
#print axioms Paper7.NativeJetExpression.computed
