import Paper7.AlgebraPermissionResidueCircuit

/-! A short decoder stage computes the common array of Fermat coordinates
once, then emits its floor quotient and its literal bits at one width. -/

namespace Paper7.PermissionBlockCircuit

open TreeDescent PermissionBlockFeatures PermissionResidueCircuit BinaryPanel WordSimulation
open scoped BigOperators Classical

def channel {s : ℕ} (j : Fin (s+1)) : Option (Fin s) :=
  if h : j.val < s then some ⟨j.val,h⟩ else none

@[simp] theorem channel_bit {s : ℕ} (j : Fin s) : channel j.castSucc = some j := by
  simp [channel,j.isLt]

@[simp] theorem channel_quotient (s : ℕ) : channel (Fin.last s) = none := by simp [channel]

def outputs (s w : ℕ) : Circuit ℤ (Fin (s+1)) (Fin (s+1)) :=
  .bundle (fun j => post s w (channel j))

def block (s w : ℕ) : Block (Fin (w+cap s)) (Port (s+1) w) :=
  .seq (collect (s+1) (feature s w)) (IntegerCircuit.compile w (outputs s w))

theorem run (s w x : ℕ) (j : Fin (s+1)) (i : Fin w) :
    (block s w).run (enc (w+cap s) x) (j,i) = enc w (target s x (channel j)) i := by
  have feed : (collect (s+1) (feature s w)).run (enc (w+cap s) x) = IntegerCircuit.words w (state s x) := by
    funext ⟨v,t⟩
    rw [collect_run,feature_run]
    rfl
  change (IntegerCircuit.compile _ _).run ((collect _ _).run _) (j,i) = _
  rw [feed,IntegerCircuit.run]
  exact congrFun (residue (post_run s w x (channel j))) i

def price (s q : ℕ) :=
  let G := gateBudget q
  (s+1)*(2+3*s*G) + (2+(s+1)*2^s*(s*(q+4)+q*(6*s+3)+2)*G)

theorem cost (s w q : ℕ) (room : w+cap s ≤ q) : (block s w).gates ≤ price s q := by
  let G := gateBudget q
  have mono {j : ℕ} (hj : j ≤ q) : gateBudget j ≤ G :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : j+1≤q+1) _)
  have each (j : Fin (s+1)) : (feature s w j).gates ≤ 2+3*s*G :=
    (feature_cost s w j).trans (Nat.add_le_add_left (Nat.mul_le_mul (by have := j.isLt; omega) (mono room)) _)
  have fs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at fs
  have g : w ≤ q := by omega
  have postFee : s*(w+4)+w*(6*s+3)+2 ≤ s*(q+4)+q*(6*s+3)+2 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ g)) _
  have ps := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin (s+1)) _ =>
    (post_cost s w (channel j)).trans (Nat.mul_le_mul_left (2^s) postFee))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at ps
  have chart := IntegerCircuit.cost (B := w) (outputs s w)
  change (collect (s+1) (feature s w)).gates + (IntegerCircuit.compile w (outputs s w)).gates ≤ _
  rw [collect_cost]
  refine Nat.add_le_add fs (chart.trans (Nat.add_le_add_left ?_ 2))
  rw [Nat.mul_assoc (s+1) (2^s)]
  exact Nat.mul_le_mul ps (mono g)

#print axioms run
#print axioms cost

end Paper7.PermissionBlockCircuit
