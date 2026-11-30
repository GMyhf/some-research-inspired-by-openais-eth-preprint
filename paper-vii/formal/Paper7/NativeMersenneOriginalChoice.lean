import Paper7.NativeMersenneOldBits

/-! Every exponent tuple is an actual finite column of the printed
recurrence, and the degree filter at this root accepts it. -/
noncomputable section
namespace Paper7.NativeMersenne
open NativePhysicalSlots NativePackets NativeTiles FiniteTiles FinitePrecision NativeCauchy ModeLabels SelectedRows SelectedPacket NativePacketSum NativeObstruction
open scoped BigOperators

theorem row_fit (a:ℕ) (pos:0<a) (hk:k≤2^a/2) (s:Symbols B groups) (room:2*k≤n)
    (β:Picked s→AddressOf (Fin (2*k)) k) (b:Block B groups):
    (chosenAddress s room β b.1 b.2).degree≤((fullSheet a B).tile s 0).rows b.1 b.2:=by
  rcases b with ⟨p,g⟩
  by_cases cross:s p false≠s p true
  · by_cases eq_:g=s p true
    · subst g
      rw [chosen_at s room β p cross,histogram_degree,Fintype.card_fin]
      have eq_:=Fintype.card_congr (parityRows a pos s p cross false)
      rw [Fintype.card_fin,Fintype.card_fin] at eq_;exact hk.trans_eq eq_
    · rw [other_at s room β p g eq_,Finsupp.degree_zero];omega
  · rw [fixed_zero s room β p (not_ne_iff.mp cross),Finsupp.degree_zero];omega

def actualChoice (a:ℕ) (pos:0<a) (hk:k≤2^a/2) (s:Symbols B groups) (room:2*k≤n)
    (β:Picked s→AddressOf (Fin (2*k)) k):Pick (Modes s 0 n) (wires (fullSheet a B).layout):=
  fun b=>⟨chosenAddress s room β b.1 b.2,by
    let L:=(fullSheet a B).tile s 0
    apply (row_fit a pos hk s room β b).trans
    rw [←total_rows L]
    exact Finset.single_le_sum (f:=fun b:Block B groups=>L.rows b.1 b.2) (fun _ _=>Nat.zero_le _) (Finset.mem_univ b)⟩

theorem choice_limit (a:ℕ) (pos:0<a) (hk:k≤2^a/2) (s:Symbols B groups) (room:2*k≤n)
    (β:Picked s→AddressOf (Fin (2*k)) k):
    totalDegreeOf (actualChoice a pos hk s room β)≤wires (fullSheet a B).layout:=by
  apply LE.le.trans _ (total_rows ((fullSheet a B).tile s 0)).le
  apply Finset.sum_le_sum;intro b _;exact row_fit a pos hk s room β b

theorem unique_choice (a:ℕ) (pos:0<a) (hk:k≤2^a/2) (s:Symbols B groups) (room:2*k≤n):
    Function.Injective (actualChoice a pos hk s room):=by
  intro β γ eq_;apply is_injective s room
  exact congrArg (fromPick s) eq_

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.choice_limit
#print axioms Paper7.NativeMersenne.unique_choice
