import Paper7.NativePhysicalTileSheet
import Paper7.NativePacketWeightRaw

/-! The original strict weighted address budget bounds every physical
exponent, the choice width, and all dimensions of the public packet
machine. These estimates include sparse empty groups and tiles. -/
namespace Paper7.NativePhysicalSlots
open NativePackets NativeTiles ModeLabels SelectedRows NativeOriginalSourceFactors
open scoped BigOperators

variable {a B d K:ℕ} (s:Symbols B 64) (β:Address s d K)
def weight:ℕ:=∑p,∑g,SelectedPacket.localWeight s β p g

theorem exponent_le (p:Fin B) (g:Fin 64) (r:Tile d) (k:Fin K):dense β p g r k≤weight s β:=by
  classical
  by_cases h:Crossing s p g r
  · let q:Target s p g d K:=(⟨r,h⟩,k)
    have term:β p g q*(q.2.val+1)≤SelectedPacket.localWeight s β p g:=
      Finset.single_le_sum (f:=fun v:Target s p g d K=>β p g v*(v.2.val+1)) (fun _ _=>Nat.zero_le _) (Finset.mem_univ q)
    have group:SelectedPacket.localWeight s β p g≤∑j,SelectedPacket.localWeight s β p j:=
      Finset.single_le_sum (f:=fun j=>SelectedPacket.localWeight s β p j) (fun _ _=>Nat.zero_le _) (Finset.mem_univ g)
    have packet:(∑j,SelectedPacket.localWeight s β p j)≤weight s β:=
      Finset.single_le_sum (f:=fun u=>∑j,SelectedPacket.localWeight s β u j) (fun _ _=>Nat.zero_le _) (Finset.mem_univ p)
    rw [dense,dif_pos h];change β p g q≤_
    exact (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans (term.trans (group.trans packet))
  · rw [dense,dif_neg h];exact Nat.zero_le _

theorem field_bound (w:ℕ) (budget:weight s β<w) (p:Fin B) (g:Fin 64) (r:Tile d) (k:Fin K):dense β p g r k<2^w.size:=
  (exponent_le s β p g r k).trans_lt (budget.trans (Nat.size_le.mp le_rfl))

def actual (P:Sheet a B) (s:Symbols B 64) (w ell n d K:ℕ) (t:FinitePrecision.Word (a+1)) (p:Fin B) (g:Fin 64):Fin 17→ℕ:=
  NativePacketWeight.parameters w ell n a d (slots (colMask P s d p g)).length K w.size 5 g.val 64
    (slots (rowMask P s d p g)).length (NativePacketWeight.choiceWidth d K) t.val

theorem dimensions (P:Sheet a B) (s:Symbols B 64) (w ell n d K:ℕ) (t:FinitePrecision.Word (a+1)) (p:Fin B) (g:Fin 64) (small:d<a):
    ∀i,actual P s w ell n d K t p g i≤64+2*2^a+w+ell+n+K:=by
  have pw:0<2^a:=Nat.two_pow_pos _
  have ar:a≤2^a:=Nat.le_of_lt (Nat.lt_two_pow_self)
  have wle:w.size≤w:=Nat.size_le.mpr Nat.lt_two_pow_self
  have kle:K.size≤K:=Nat.size_le.mpr Nat.lt_two_pow_self
  have ct:2^(d+1)≤2^a:=Nat.pow_le_pow_right (by decide) small
  have half:2^d≤2^a:=Nat.pow_le_pow_right (by decide) (Nat.le_of_lt small)
  have t_:t.val<2*2^a:=by simpa only [pow_succ,Nat.mul_comm] using ZMod.val_lt t
  have cl:=(count (colMask P s d p g));have rw_:=(count (rowMask P s d p g))
  have gr:=g.isLt
  intro i;fin_cases i
  · change w≤_;omega
  · change ell≤_;omega
  · change n≤_;omega
  · change a≤_;omega
  · change d≤_;omega
  · change (slots (colMask P s d p g)).length≤_;omega
  · change K≤_;omega
  · change w.size≤_;omega
  · change 2^(d+1)≤_;omega
  · change 2^d≤_;omega
  · change 5≤_;omega
  · change g.val≤_;omega
  · change 64≤_;omega
  · change (slots (rowMask P s d p g)).length≤_;omega
  · change d+1+K.size≤_;omega
  · change t.val≤_;omega
  · change 2^a≤_;omega

end Paper7.NativePhysicalSlots
#print axioms Paper7.NativePhysicalSlots.field_bound
#print axioms Paper7.NativePhysicalSlots.dimensions

