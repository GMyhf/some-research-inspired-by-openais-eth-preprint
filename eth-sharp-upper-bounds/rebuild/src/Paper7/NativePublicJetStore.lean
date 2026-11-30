import Paper7.NativePublicJetLiteral
import Paper7.NativeJetStore

/-! Public scalar construction writes back to the requested original
coordinate bank, with a precise frame rule for every other earlier cell. -/
namespace Paper7.NativePublicJet
open NativeBinary NativeJetBinaryPower NativeJetInteger WordSimulation.MultiTape
  CounterCode.Stmt.Emitter Interpreter Flat CircuitLanguages.Preparation
  FinitePrecision PermissionJetRingRegisters Polynomial
open scoped Polynomial

theorem result_above (w ell e s n b : Term k) (v:Fin k→ℕ):
    b.eval v<(resultT w ell e s n b).eval v:=by
  have space:=ResidueDigits.space s n b v
  simp only [resultT,unsigned_end,unsignedEnd,pos,startBase,NativeJetInteger.unitBase,capT,fieldT,
    Term.plus,Term.eval,Bin.eval]
  omega

def store (w ell e s n d b : Term k):Family k:=
  .seq (code w ell e s n b)
    (copyTemplate (NativeJetStore.sizeT w ell e) (resultT w ell e s n b) d)

theorem stored (w ell e s n d b : Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ}
    (degree:f.natDegree=r+1) (ed:e.eval v=r+1)
    (m : ℤ→Bool) (bound:n.eval v<2^(s.eval v+1))
    (dest:d.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤b.eval v+1):
    let out:=rows 0 m ((store w ell e s n d b).rows v)
    (∀j:ℕ,j≤b.eval v →
      (j<d.eval v ∨ d.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤j) → out j=m j) ∧
    rep f hm degree out (d.eval v) (n.eval v:AlgebraWord f (w.eval v) (ell.eval v)):=by
  have first:=value w ell e s n b v f hm degree ed m bound
  have above:=result_above w ell e s n b v
  have size_:(NativeJetStore.sizeT w ell e).eval v=NativeJetStore.size (w.eval v) (ell.eval v) (r+1):=by
    simp only [NativeJetStore.sizeT,Term.times_value,ed,NativeJetStore.size]
  dsimp only;simp only [store,Family.rows,rows_append,copy_template,size_]
  refine ⟨?_,NativeJetStore.copied f hm degree _ _ _ _ (Or.inr (by omega)) first.2⟩
  intro j hj away
  exact (copy_other _ _ _ j _ away).trans (first.1 j hj)

#print axioms stored
end Paper7.NativePublicJet
