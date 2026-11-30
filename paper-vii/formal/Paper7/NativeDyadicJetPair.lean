import Paper7.NativePublicJetSign

/-! The actual signed odd part and positive slope are constructed in
two consecutive coordinate banks, retaining all other prefix memory. -/
namespace Paper7.NativeDyadic
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters Polynomial
open scoped Polynomial

def secondT (w ell e d:Term k):Term k:=d.plus (NativeJetStore.sizeT w ell e)
def pair (w ell e L a s t q d cap:Term k):Family k:=
  .seq (NativePublicJet.signed w ell e L a t q d cap)
    (NativePublicJet.store w ell e L s (secondT w ell e d) cap)

theorem pair_value (w ell e L a s t q d cap:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ}
    (degree:f.natDegree=r+1) (ed:e.eval v=r+1)
    (m:ℤ→Bool) (ha:a.eval v≤L.eval v) (hs:s.eval v≤L.eval v)
    (dest:d.eval v+2*NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤cap.eval v+1):
    let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
    let out:=rows 0 m ((pair w ell e L a s t q d cap).rows v)
    (∀j:ℕ,j≤cap.eval v → (j<d.eval v ∨ d.eval v+2*S≤j) → out j=m j) ∧
    rep f hm degree out (d.eval v)
      (NativePublicJet.sign (t.eval v) (q.eval v) (a.eval v):AlgebraWord f (w.eval v) (ell.eval v)) ∧
    rep f hm degree out (d.eval v+S) (s.eval v:AlgebraWord f (w.eval v) (ell.eval v)):=by
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
  have pos_:(secondT w ell e d).eval v=d.eval v+S:=by
    simp only [secondT,Term.plus,Term.eval,Bin.eval,NativeJetStore.sizeT,Term.times_value,ed];rfl
  have first:=NativePublicJet.signed_value w ell e L a t q d cap v f hm degree ed m ha (by omega)
  have big:L.eval v+1<2^(L.eval v+1):=Nat.lt_two_pow_self
  have second:=NativePublicJet.stored w ell e L s (secondT w ell e d) cap v f hm degree ed
    (rows 0 m ((NativePublicJet.signed w ell e L a t q d cap).rows v)) (by omega) (by rw [pos_];omega)
  dsimp only at second
  rw [pos_] at second
  have keep_:=NativeJetStore.keep f hm degree _ second.1 (by omega : d.eval v+S≤cap.eval v+1)
    (Or.inl le_rfl) first.2
  dsimp only;simp only [pair,Family.rows,rows_append]
  refine ⟨?_,keep_,second.2⟩
  intro j hj away
  exact (second.1 j hj (by change j<d.eval v+S ∨ d.eval v+S+S≤j;omega)).trans
    (first.1 j hj (by omega))

#print axioms pair_value
end Paper7.NativeDyadic
