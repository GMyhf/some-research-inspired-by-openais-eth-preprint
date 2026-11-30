import Paper7.PermissionBareSegmentBits

/-! A single test covers every full ordered pair of words and every
rank in that class. It is shared by the four-seat exposure segments
and the twice-as-deep baseline array. -/
namespace Paper7.PermissionBareSegmentBits
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open PermissionExposedFirstFit PermissionExposedPackingFormula
open DNNF.Explicit.NativeLayout CircuitLanguages.Preparation.ResidueSlices

def shifted (x:Term d):Term d:=(Term.constant 4096).times x
def test (A K Q R H s:Term d):Formula d:=
  any3 Q R (.binary (· && ·)
    (eqF (up3 s) (key (up3 Q) (up3 H) (shifted (row_ d)) (shifted (col_ d)) (z_ d)))
    (lastBit (up3 A) (up3 K) (up3 Q) (up3 R) (row_ d) (col_ d) (z_ d)))

def Old {q:ℕ} [NeZero q] (R K:ℕ) (es:ℕ→Pair q) (H s:ℕ):Prop:=
  ∃r c:Fin q,∃z<R,s=coord q H (4096*r.val) (4096*c.val) z ∧ z<state R es K r c

theorem tested (A K Q R H s:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (q:ℕ) [NeZero q] (es:ℕ→Pair q)
    (qq:Q.eval v=q) (data_:returned (R.eval v) (K.eval v) (A.eval v) es m):
    Means (test A K Q R H s) v m (A.eval v+PermissionExposedMeasuredLayout.cells (K.eval v) q (R.eval v))
      (Old (R.eval v) (K.eval v) es (H.eval v) (s.eval v)):=by
  let dest:=A.eval v+PermissionExposedMeasuredLayout.cells (K.eval v) q (R.eval v)
  let P (r c z:ℕ):Prop:=s.eval v=coord q (H.eval v) (4096*r) (4096*c) z ∧
    ∃hr:r<q,∃hc:c<q,z<state (R.eval v) es (K.eval v) ⟨r,hr⟩ ⟨c,hc⟩
  apply equal (p:=∃r<Q.eval v,∃c<Q.eval v,∃z<R.eval v,P r c z)
  · apply cube;intro r hr c hc z hz
    let w:=triple v r c z
    obtain ⟨r₀,c₀,z₀⟩:=names v r c z
    have h₁:r<q:=hr.trans_eq qq;have h₂:c<q:=hc.trans_eq qq
    apply both
    · apply equal (eq_checked _ _ w m dest)
      simp only [key_value,shifted,Term.times_value,Term.eval,raised,r₀,c₀,z₀,qq,w]
    · have readBits:=last_read (up3 A) (up3 K) (up3 Q) (up3 R) (row_ d) (col_ d) (z_ d) w m q es ⟨r,h₁⟩ ⟨c,h₂⟩
        ((raised ..).trans qq) r₀ c₀ (by rw [z₀,raised];exact hz) (by simpa only [w,raised] using data_)
      rw [show w=triple v r c z from rfl,raised,raised,raised,z₀] at readBits
      exact equal readBits ⟨fun h=>⟨h₁,h₂,h⟩,fun ⟨_,_,h⟩=>h⟩
  · constructor
    · rintro ⟨r,_,c,_,z,hz,key_,hr,hc,yes⟩
      exact ⟨⟨r,hr⟩,⟨c,hc⟩,z,hz,key_,yes⟩
    · rintro ⟨r,c,z,hz,id,yes⟩
      exact ⟨r.val,r.isLt.trans_eq qq.symm,c.val,c.isLt.trans_eq qq.symm,z,hz,id,r.isLt,c.isLt,yes⟩

end Paper7.PermissionBareSegmentBits
#print axioms Paper7.PermissionBareSegmentBits.tested
