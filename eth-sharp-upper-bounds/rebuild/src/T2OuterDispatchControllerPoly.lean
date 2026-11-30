import T2OuterDispatchControllerBytes
import T2OuterDispatchQueryPoly

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryCodeParams

local infixl:65 " +ₚ " => ResourcePoly.plus
local infixl:70 " *ₚ " => ResourcePoly.times
local notation "⟪" x "⟫" => ResourcePoly.constant x
private abbrev Lp : ResourcePoly := .len

def tannerAddrPoly (k : Nat) : ResourcePoly :=
  tannerSlotPoly k *ₚ (⟪2⟫ *ₚ tannerMPoly k +ₚ ⟪1⟫) +ₚ ⟪1⟫

def tannerSourcePoly (k : Nat) : ResourcePoly :=
  Lp +ₚ ⟪2⟫ +ₚ ⟪4⟫ *ₚ tannerMPoly k +ₚ
    ⟪k⟫ *ₚ tannerMPoly k *ₚ (⟪8⟫ *ₚ Lp +ₚ ⟪4⟫)

def tannerBankPoly (k : Nat) : ResourcePoly :=
  ⟪2⟫ *ₚ tannerBPoly k +ₚ ⟪1⟫ +ₚ
    (⟪3⟫ *ₚ Lp) *ₚ (⟪2⟫ *ₚ (tannerMPoly k *ₚ (⟪2⟫ *ₚ tannerAddrPoly k +ₚ ⟪1⟫)) +ₚ ⟪1⟫)

def tannerControllerPoly (k : Nat) : ResourcePoly :=
  let R := tannerAddrPoly k
  let C := Lp +ₚ ⟪1⟫
  ⟪6⟫ *ₚ Lp +ₚ ⟪8⟫ *ₚ R +ₚ ⟪4⟫ *ₚ C +ₚ ⟪4⟫ *ₚ tannerSourcePoly k +ₚ
    ⟪2⟫ *ₚ tannerBankPoly k +ₚ ⟪12⟫ +ₚ (⟪3⟫ *ₚ Lp) *ₚ (⟪2⟫ *ₚ R +ₚ ⟪1⟫) +ₚ
    ⟪6⟫ *ₚ R +ₚ ⟪2⟫ *ₚ C +ₚ ⟪4⟫ +ₚ C

theorem measured_controller_width_poly {k : Nat} (s : GreedyPlan k)
    (b : s.B=certifiedB k s.table.n)
    (w : s.table.w=distanceDenom s.table.clauses.length s.B *
      (Nat.log 2 (2*s.table.clauses.length)+1))
    (density : s.table.clauses.length≤s.table.n*s.B) :
    controllerByteBound s≤(tannerControllerPoly k).eval (s.table.n+1) := by
  let n := s.table.n
  let m := s.table.clauses.length
  let V := n+1
  have density' : m≤n*certifiedB k n := by
    have d := density
    rw [b] at d
    exact d
  have hn : n≤V := Nat.le_succ _
  have hc : n+1≤V+1 := Nat.le_succ _
  have hm : m≤(tannerMPoly k).eval V := tanner_m_poly k n m density'
  have hb : s.B≤(tannerBPoly k).eval V := by
    rw [b]
    exact tanner_B_poly k n
  have hslots : distanceDenom m s.B≤(tannerSlotPoly k).eval V := by
    rw [b]
    exact tanner_slot_poly k n m density'
  have hl : Nat.log 2 (2*m) + 1≤2*(tannerMPoly k).eval V+1 :=
    Nat.add_le_add_right ((Nat.log_le_self _ _).trans (Nat.mul_le_mul_left 2 hm)) 1
  have hw : s.table.w+1≤(tannerAddrPoly k).eval V := by
    change s.table.w+1≤(tannerAddrPoly k).eval V
    unfold tannerAddrPoly
    simp only [ResourcePoly.eval]
    rw [w]
    exact Nat.add_le_add_right (Nat.mul_le_mul hslots hl) 1
  have hs : canonicalByteBound k n m≤(tannerSourcePoly k).eval V := by
    unfold canonicalByteBound tannerSourcePoly Lp
    simp only [ResourcePoly.eval]
    gcongr
  have hr : totalRows m s.B≤3*V :=
    (totalRows_le s.nPos s.table.inhabitedBank s.Bpos density).trans (Nat.mul_le_mul_left _ hn)
  have hB : basisPayloadBound s≤(tannerBankPoly k).eval V := by
    unfold basisPayloadBound tannerBankPoly Lp
    simp only [ResourcePoly.eval]
    change 2*s.B+1+totalRows m s.B*(2*(m*(2*(s.table.w+1)+1))+1) ≤ _
    gcongr
  unfold controllerByteBound stateByteBound tannerControllerPoly Lp
  simp only [ResourcePoly.eval]
  change 6*n+8*(s.table.w+1)+4*(n+1)+4*canonicalByteBound k n m+
      2*basisPayloadBound s+12+(3*n)*(2*(s.table.w+1)+1)+6*(s.table.w+1)+
      2*(n+1)+4+(n+1) ≤ _
  gcongr

#print axioms measured_controller_width_poly
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer