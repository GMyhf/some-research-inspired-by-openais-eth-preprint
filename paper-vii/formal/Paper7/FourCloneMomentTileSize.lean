import Paper7.FourCloneMomentScreened
import Paper7.FinitePrecisionNativeTileMap

/-! True source-tile order and number of retained pin positions. No
slot contributes twice, the last permitted power fits its original
screened menu, and the sum of all tile capacities for the chosen pins
is exactly the number of original unary clauses. -/
noncomputable section
namespace Paper7.FourCloneMoment.Mode
open NativePackets NativeTiles ModeLabels NativeDfsBudget.Original
open scoped Classical BigOperators
variable {a B r n:ℕ} {G:Layout a B} (L:TileMap G 0 r) (s:Symbols B r)
theorem within (p:Fin B) (g:Fin r) (u:Tile 0) (j:Fin (L.cols p g u)) (live:0<a):
    L.indices p g u j<2^(a-1):=by
  have h:=(G.colSlot p (L.colAt p ⟨g,u,j⟩)).isLt
  rw [L.physical] at h
  obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero live.ne'
  simp only [pow_succ 2 v,Nat.succ_sub_one] at h ⊢
  change u.val+2*(L.indices p g u j)<2^v*2 at h;omega
theorem tile_size (p:Fin B) (g:Fin r) (u:Tile 0) (live:0<a):L.cols p g u≤2^(a-1):=by
  let into:Fin (L.cols p g u)→Fin (2^(a-1)):=fun j=>⟨L.indices p g u j,within L p g u j live⟩
  simpa only [Fintype.card_fin] using (Fintype.card_le_of_injective into (fun _ _ eq_=>(L.indices p g u).injective (congrArg Fin.val eq_)))
theorem addresses (p:Fin B) (u:Tile 0) (m:ℕ) (room:0<m) (live:0<a) (precision:2^(a-1)≤n)
    (apart:src s p u≠dst s p u) (pins:Finset (Fin (L.cols p (src s p u) u))) (b:Fin pins.card):
    ∃order:Fin n,order.val=b.val ∧ ∃z:Screened s 0 n m,address s z.val=singleton s p u order:=by
  have full:pins.card≤L.cols p (src s p u) u:=by simpa using Finset.card_le_univ pins
  have lt:=((b.isLt.trans_le full).trans_le (tile_size L p _ u live)).trans_le precision
  exact ⟨⟨b.val,lt⟩,rfl,(legal s p u ⟨b.val,lt⟩ apart m room).1⟩
theorem all_queries {V T:Type} [Fintype V] [Fintype T] [DecidableEq T] (tile:V→T):
    (∑t:T,Fintype.card {v:V//tile v=t})+64=Fintype.card V+64:=by
  rw [←Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv tile)]
end Paper7.FourCloneMoment.Mode
#print axioms Paper7.FourCloneMoment.Mode.addresses
#print axioms Paper7.FourCloneMoment.Mode.all_queries
