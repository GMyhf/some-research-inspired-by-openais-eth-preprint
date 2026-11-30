import Paper7.AlgebraPermissionBridgeOracleTerminal
import Mathlib.Data.Nat.Log

/-! Uniform bit-width of all accepted component products, intermediate
factorials and full graph counts; the recursion may visit arbitrary
induced subgraphs. -/
namespace Paper7.PermissionBridgeWords
open Finset PermissionBridgeReach PermissionBridgeCycles PermissionBridgeBrute PermissionBridgeEvaluator

variable {V:Type} [Fintype V] [LinearOrder V] (G:Graph V)(a d:V)

def width (n:ℕ):ℕ:=n*Nat.clog 2 (n+2)+1

theorem fits {m n k:ℕ} (sub:m≤n) (bound:k≤m.factorial):k<2^width n:=by
  have factor:=Nat.factorial_le sub
  have num:n≤2^Nat.clog 2 (n+2):=(Nat.le_add_right n 2).trans (Nat.le_pow_clog (by decide) _)
  have pow:n^n≤(2^Nat.clog 2 (n+2))^n:=Nat.pow_le_pow_left num _
  rw [←pow_mul,Nat.mul_comm (Nat.clog _ _) n] at pow
  have le:=((bound.trans factor).trans (Nat.factorial_le_pow n)).trans pow
  have positive:0<2^(n*Nat.clog 2 (n+2)):=by positivity
  unfold width;rw [pow_succ];omega

theorem path_count (N:ℕ)(sub:Fintype.card V≤N):Nat.card (PermissionBridgeSplit.Paths G a d)<2^width N:=by
  rw [←PermissionBridgeBrute.path_count G a d]
  apply fits sub
  simpa only [card_univ,Fintype.card_perm] using (card_le_card (filter_subset _ (univ:Finset (Equiv.Perm V))))

include a in
theorem cycles (N:ℕ)(sub:Fintype.card V≤N):Nat.card (Cycles G)<2^width N:=by
  rw [←cycle_count G a]
  apply fits sub
  simpa only [card_univ,Fintype.card_perm] using (card_le_card (filter_subset _ (univ:Finset (Equiv.Perm V))))

theorem intermediate (fuel N k:ℕ)(sub:Fintype.card V≤N)(computed:(run fuel G a d).answer=some k):k<2^width N:=by
  rw [sound fuel G a d k computed];exact path_count G a d N sub

#print axioms fits
#print axioms intermediate
#print axioms cycles
end Paper7.PermissionBridgeWords
