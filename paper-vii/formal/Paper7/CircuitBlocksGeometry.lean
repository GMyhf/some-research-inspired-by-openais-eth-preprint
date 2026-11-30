import Paper7.CircuitEncodingCoordinates
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! Physical gate-preserving layouts. Each edge contributes precisely
two endpoint slots. Different names read at a block occupy different
slots even when fan-out of one name inside that block is free. -/

namespace Paper7.CircuitBlocks
open SharedCircuit CircuitEncoding
open scoped BigOperators
variable {w n : ℕ} {B E : Type} [Fintype B] [DecidableEq B] [Fintype E]

structure Layout (w n : ℕ) (B E : Type) where
  block : Fin n→B
  owner : Fin w→B
  privateBit : Fin w→Bool
  endpoint : E×Bool→B
  name : E×Bool→Option (Fin w)

def Layout.privateNames (L : Layout w n B E) (b : B) : Finset (Fin w) :=
  Finset.univ.filter (fun i => L.privateBit i=true ∧ L.owner i=b)

def Layout.slots (L : Layout w n B E) (b : B) : Finset (E×Bool) :=
  Finset.univ.filter (fun e => L.endpoint e=b)

noncomputable def Layout.portNames (L : Layout w n B E) (b : B) : Finset (Fin w) := by
  classical
  exact (L.slots b).biUnion (fun e => (L.name e).toFinset)

noncomputable def Layout.access (L : Layout w n B E) (b : B) := L.privateNames b∪L.portNames b

omit [Fintype B] in
theorem Layout.port_bound (L : Layout w n B E) (b : B) : (L.portNames b).card≤(L.slots b).card := by
  classical
  unfold Layout.portNames
  calc
    _ ≤ ∑e∈L.slots b,(L.name e).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑_e∈L.slots b,1 := Finset.sum_le_sum (fun e _ => by cases L.name e <;> simp)
    _ = _ := by simp

theorem Layout.slot_total (L : Layout w n B E) : (∑b,(L.slots b).card)=2*Fintype.card E := by
  classical
  have eq := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (E×Bool))
    (Finset.univ : Finset B) L.endpoint
  simpa [Layout.slots,Nat.mul_comm] using eq

omit [Fintype E] in
theorem Layout.private_total (L : Layout w n B E) : (∑b,(L.privateNames b).card)≤w := by
  classical
  let s := Finset.univ.filter (fun i => L.privateBit i=true)
  have eq := Finset.sum_card_fiberwise_eq_card_filter s (Finset.univ : Finset B) L.owner
  have card : (∑b,(L.privateNames b).card)=s.card := by
    simpa [s,Layout.privateNames,Finset.filter_filter] using eq
  rw [card]
  exact (Finset.card_le_univ s).trans_eq (Fintype.card_fin w)

def direct : {n : ℕ} → Program (Op (Fin w)) n → Fin n → List (Fin w)
  | _,.empty => Fin.elim0
  | _,.push p g => Fin.cases (gateNames g) (direct p)

def AllPairs (p : Program (Op (Fin w)) n) : Prop :=
  ∀i j : Fin w,i<j → ∃k,i∈direct p k ∧ j∈direct p k

def Respects (L : Layout w n B E) (p : Program (Op (Fin w)) n) : Prop :=
  ∀k i,i∈direct p k → i∈L.access (L.block k)

omit [Fintype B] in
theorem Layout.pair_cover (L : Layout w n B E) (p : Program (Op (Fin w)) n)
    (pairs : AllPairs p) (legal : Respects L p) (i j : Fin w) (distinct : i≠j) :
    ∃ b,i∈L.access b ∧ j∈L.access b := by
  rcases lt_or_gt_of_ne distinct with before | after
  · obtain ⟨k,hi,hj⟩ := pairs i j before
    exact ⟨L.block k,legal k i hi,legal k j hj⟩
  · obtain ⟨k,hj,hi⟩ := pairs j i after
    exact ⟨L.block k,legal k i hi,legal k j hj⟩

theorem Layout.pair_bound (L : Layout w n B E) (p : Program (Op (Fin w)) n)
    (pairs : AllPairs p) (legal : Respects L p) (h delta : ℕ)
    (privateCap : ∀b,(L.privateNames b).card≤h) (degree : ∀b,(L.slots b).card≤delta) :
    w*(w-1-h)≤2*delta*(w+Fintype.card E) := by
  classical
  let big := (Finset.univ : Finset (Fin w)).offDiag
  let cells (b : B) := (L.access b).offDiag
  have subset : big⊆Finset.univ.biUnion cells := by
    intro ij inside
    have ne := (Finset.mem_offDiag.mp inside).2.2
    obtain ⟨b,l,r⟩ := L.pair_cover p pairs legal ij.1 ij.2 ne
    exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,Finset.mem_offDiag.mpr ⟨l,r,ne⟩⟩
  have counted := (Finset.card_le_card subset).trans Finset.card_biUnion_le
  have one (b : B) :
      (cells b).card≤(h+2*delta)*(L.privateNames b).card+delta*(L.portNames b).card := by
    let a := (L.portNames b).card
    let q := (L.privateNames b).card
    have reach : (L.access b).card≤q+a := Finset.card_union_le ..
    have sq := Nat.mul_le_mul reach reach
    have d : a≤delta := (L.port_bound b).trans (degree b)
    have hq : q≤h := privateCap b
    have qq := Nat.mul_le_mul_right q hq
    have qa := Nat.mul_le_mul_right q d
    have aa := Nat.mul_le_mul_right a d
    change (L.access b).offDiag.card≤(h+2*delta)*q+delta*a
    rw [Finset.offDiag_card]
    apply (Nat.sub_le _ _).trans
    nlinarith only [sq,qq,qa,aa]
  have ports := (Finset.sum_le_sum (fun b _ => L.port_bound b)).trans_eq L.slot_total
  have total := counted.trans (Finset.sum_le_sum (fun b _ => one b))
  simp only [big,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin,Finset.sum_add_distrib,
    ←Finset.mul_sum] at total
  have pcharge := Nat.mul_le_mul_left (h+2*delta) L.private_total
  have echarge := Nat.mul_le_mul_left delta ports
  by_cases no : w-1≤h
  · rw [Nat.sub_eq_zero_of_le no,Nat.mul_zero]; exact Nat.zero_le _
  · have ww : 1≤w := by omega
    have dh := Nat.sub_add_cancel (show h≤w-1 by omega)
    have dw := Nat.sub_add_cancel ww
    have z := Nat.mul_le_mul_left w (show 1≤w by omega)
    simp only [Nat.mul_one] at z
    have diff := Nat.sub_add_cancel z
    nlinarith only [total,pcharge,echarge,dh,dw,diff,congrArg (w*·) dh,congrArg (w*·) dw]

end Paper7.CircuitBlocks
#print axioms Paper7.CircuitBlocks.Layout.pair_bound
