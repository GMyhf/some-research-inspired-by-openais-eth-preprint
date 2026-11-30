import Paper7.FourCloneMomentRealMass
import Paper7.FourCloneMomentIntegralRow

/-! The exact integer derivative magnitude is recoverable from the
graph-only bounded-marginal formula. Its value is strictly positive
and bounded by twice the original unmarked mass of this target. -/
noncomputable section
namespace Paper7.FourCloneMoment.MarkedRows
open NativeNetwork NativePackets NativeTiles ModeLabels
open scoped BigOperators Classical
def magnitude (q:ℚ):ℕ:=q.num.natAbs
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool) {a B d r:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F d r)
  (s:Symbols B r) (live:0<a) (pr:Printed O.tiles s) (g:Fin r) (sep:Routing.separate F)
include live pr sep in
theorem magnitude_real (k:Fin B) (i:Fin (O.tiles.rows k g)):
    let T:=differentiated G reg σ F O s g k i
    T= -(magnitude T:ℚ) ∧ 0<magnitude T ∧ magnitude T≤2*CNF.baseNat G reg σ F O g:=by
  let T:=differentiated G reg σ F O s g k i
  have used:=signed G reg σ F O s live pr g sep k i
  obtain ⟨v,h⟩:=integer G reg σ F O s live pr g k i
  change (v:ℚ)=T at h
  have vneg:v<0:=by exact_mod_cast (h.trans_lt used.2)
  have m:magnitude T=v.natAbs:=by rw [←h];simp [magnitude]
  have coef:((v.natAbs:ℕ):ℤ)= -v:=by rw [Int.natCast_natAbs,abs_of_neg vneg]
  have same:T= -(magnitude T:ℚ):=by rw [m,←h];exact_mod_cast (by omega:v= -(v.natAbs:ℤ))
  have cap:((magnitude T:ℕ):ℚ)≤2*(CNF.baseNat G reg σ F O g:ℚ):=by linarith [same,used.1]
  exact ⟨same,m ▸ Int.natAbs_pos.mpr vneg.ne,by exact_mod_cast cap⟩
end Paper7.FourCloneMoment.MarkedRows
#print axioms Paper7.FourCloneMoment.MarkedRows.magnitude_real
