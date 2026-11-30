import Paper7.NativeFamilySubcall
import Paper7.NativeJetWindow

/-! Run a genuine finite-source program in a computed, physically
cleared workspace and copy its entire result to one caller register.
All other earlier live data survive, so the call can be repeated. -/
namespace Paper7.NativeFamilyJetCall
open NativeBinary NativeFamilyBounds WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def live (w ell n result:Term k):Term k:=result.plus (NativeJetStore.sizeT w ell (n.plus (.constant 1)))
def code (F:Family k) (args:Fin k→Term d) (w ell n length source base result dest:Term d):Family d:=
  .seq (NativeFamilySubcall.code F args length source base (live w ell n result))
    (copyTemplate (NativeJetStore.sizeT w ell (n.plus (.constant 1))) (base.plus result) dest)

theorem live_value (w ell n result:Term k) (v:Fin k→ℕ):
    (live w ell n result).eval v=result.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n.eval v+1):=by
  simp only [live,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,NativeJetStore.size]

theorem value (F:Family k) (args:Fin k→Term d) (w ell n length source base result dest:Term d)
    (v:Fin d→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1)
    (nd:n.eval v=r) (m:ℤ→Bool) (xs:List Bool) (x:AlgebraWord f (w.eval v) (ell.eval v))
    (len:length.eval v=xs.length) (fits:source.eval v+length.eval v≤base.eval v)
    (raw:view m (source.eval v) (length.eval v)=xs)
    (destfit:dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤base.eval v)
    (computed:rep f hm degree (rows 0 (NativeBinary.memory xs) (F.rows (Family.Window.args args v))) (result.eval v) x):
    let out:=rows 0 m ((code F args w ell n length source base result dest).rows v)
    (∀j:ℕ,j<base.eval v →
      (j<dest.eval v ∨ dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤j) → out j=m j) ∧
    rep f hm degree out (dest.eval v) x:=by
  let mid:=rows 0 m ((NativeFamilySubcall.code F args length source base (live w ell n result)).rows v)
  have call:=NativeFamilySubcall.value F args length source base (live w ell n result) v m xs len fits raw
  have bound:=NativeFamilySubcall.live_bound F args length (live w ell n result) v
  rw [live_value,nd] at bound
  have placed:=NativeJetWindow.transported f hm degree
    (rows 0 (NativeBinary.memory xs) (F.rows (Family.Window.args args v))) mid
    (base.eval v) (result.eval v)
    ((NativeFamilySubcall.span F args length (live w ell n result)).eval v) x
    (by omega) call.2 computed
  have copied:=NativeJetStore.copied f hm degree mid (base.eval v+result.eval v) (dest.eval v) x
    (Or.inr (by omega)) placed
  dsimp only
  simp only [code,Family.rows,rows_append,copy_template,NativeJetStore.sizeT,
    Term.plus,Term.times_value,Term.eval,Bin.eval,nd]
  refine ⟨?_,copied⟩
  intro j hj away
  exact (copy_other _ _ _ j mid away).trans (call.1 j hj)

#print axioms value
end Paper7.NativeFamilyJetCall
