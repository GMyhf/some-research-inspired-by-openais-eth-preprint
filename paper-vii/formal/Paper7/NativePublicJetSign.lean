import Paper7.NativePublicJetStore
import Paper7.NativeJetStoreNegate
import Paper7.NativeDyadicNormalForm

/-! The sign of an original public grid difference is implemented by a
counter comparison and actual complete ring negation. -/
namespace Paper7.NativePublicJet
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters Polynomial
open scoped Polynomial

def sign (t q a:ℕ):ℤ:=if t≤q then -(a:ℤ) else (a:ℤ)
def signed (w ell e L a t q d cap:Term k):Family k:=
  .seq (store w ell e L a d cap)
    (.branch (t.minus q) (.constant 0) (NativeJetStore.negateT w ell e d d cap) .empty)

theorem signed_value (w ell e L a t q d cap:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ}
    (degree:f.natDegree=r+1) (ed:e.eval v=r+1)
    (m:ℤ→Bool) (bound:a.eval v≤L.eval v)
    (dest:d.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤cap.eval v+1):
    let out:=rows 0 m ((signed w ell e L a t q d cap).rows v)
    (∀j:ℕ,j≤cap.eval v →
      (j<d.eval v ∨ d.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤j) → out j=m j) ∧
    rep f hm degree out (d.eval v)
      (sign (t.eval v) (q.eval v) (a.eval v):AlgebraWord f (w.eval v) (ell.eval v)):=by
  have big:L.eval v+1<2^(L.eval v+1):=Nat.lt_two_pow_self
  have first:=stored w ell e L a d cap v f hm degree ed m (by omega) dest
  dsimp only;simp only [signed,Family.rows,rows_append,Term.minus,Term.eval,Bin.eval]
  by_cases negative:t.eval v-q.eval v=0
  · rw [if_pos negative,NativeJetStore.negate_rows,ed]
    have second:=NativeJetStore.negated f hm degree _ (d.eval v) (d.eval v) (cap.eval v)
      (a.eval v:AlgebraWord f (w.eval v) (ell.eval v)) dest dest first.2
    refine ⟨fun j hj away=>(second.1 j hj away).trans (first.1 j hj away),?_⟩
    simpa only [sign,if_pos (by omega : t.eval v≤q.eval v),Int.cast_neg,Int.cast_natCast] using second.2
  · rw [if_neg negative]
    simp only [rows]
    refine ⟨first.1,?_⟩
    simpa only [sign,if_neg (by omega : ¬t.eval v≤q.eval v),Int.cast_natCast] using first.2

theorem original_sign {m:ℕ} (t q:Word m):
    sign t.val q.val (NativeCauchy.oddGap t q).natAbs=NativeCauchy.oddGap t q:=by
  have hp:0<(NativeCauchy.content t q:ℤ):=by exact_mod_cast NativeCauchy.content_pos t q
  have split:=NativeCauchy.gap_split t q
  by_cases negative:t.val≤q.val
  · have gap_:NativeCauchy.gap t q≤0:=by unfold NativeCauchy.gap;omega
    have value_:NativeCauchy.oddGap t q≤0:=by nlinarith
    rw [sign,if_pos negative]
    exact (Int.eq_neg_natAbs_of_nonpos value_).symm
  · have gap_:0≤NativeCauchy.gap t q:=by unfold NativeCauchy.gap;omega
    have value_:0≤NativeCauchy.oddGap t q:=by nlinarith
    rw [sign,if_neg negative,Int.natCast_natAbs]
    exact abs_of_nonneg value_

#print axioms signed_value
#print axioms original_sign
end Paper7.NativePublicJet
