import Paper7.AlgebraPermissionDecoderCircuit

/-! A concrete shared finite-bit decoder of every original permission from
a single actual retained D root word. The initial exact quotient and all
successive parallel chart quotients have their stated numerical meanings. -/

namespace Paper7.PermissionPhysicalDecoder

open PermissionDecoderCircuit PermissionPacking
open PermissionBudget (blocks loss)
open PermissionBlockCircuit (price)
open PermissionBlockFeatures (cap extract)
open BinaryPanel (enc gateBudget)
open WordSimulation (Block)

def subtract (q : ℕ) : Block (Fin q) (Fin q) :=
  BinaryPanel.bind .sub (.wire id) (BinaryPanel.literal q 1)

theorem subtract_run (q a : ℕ) (pos : 0 < a) : (subtract q).run (enc q a) = enc q ((a-1 : ℕ) : ℤ) := by
  have h := BinaryPanel.bind_run .sub (.wire id) (BinaryPanel.literal q 1) (enc q a) rfl
    (BinaryPanel.literal_run 1 (enc q a))
  simpa only [subtract,BinaryPanel.arithmetic,Nat.cast_sub pos,Nat.cast_one] using h

def initial (q p r : ℕ) (room : p+r ≤ q) : Block (Fin q) (Fin r) :=
  (subtract q).project (fun i => ⟨p+i.val,by omega⟩)

theorem initial_run (q p r a : ℕ) (room : p+r ≤ q) (pos : 0 < a) (legal : 2^p ∣ a-1) :
    (initial q p r room).run (enc q a) = enc r (((a-1)/2^p : ℕ) : ℤ) := by
  funext i
  rw [initial,Block.run_project,subtract_run q a pos]
  have h : (((a-1:ℕ)):ℤ) = (2:ℤ)^p*((((a-1)/2^p:ℕ)):ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' legal).symm
  rw [h]
  exact extract (by omega) _ i

theorem initial_cost (q p r : ℕ) (room : p+r ≤ q) :
    (initial q p r room).gates ≤ q+gateBudget q := by
  rw [initial,Block.gates_project]
  have h := BinaryPanel.bind_cost (B := q) .sub (.wire (I:=Fin q) id) (BinaryPanel.literal q 1)
  simpa only [subtract,Block.gates,BinaryPanel.literal_cost,Nat.zero_add] using h

def address {p u : ℕ} (hu : 0 < u) (i : Fin p) : Fin (blocks p u) × Fin u :=
  (⟨i.val/u,(Nat.div_lt_iff_lt_mul hu).mpr (i.isLt.trans_le (PermissionDigits.blocks_cover p u hu))⟩,
    ⟨i.val%u,Nat.mod_lt _ hu⟩)

def program (q p u w : ℕ) (hu : 0 < u) (room : p+width u w (blocks p u) ≤ q) :
    Block (Fin q) (Fin p × Fin w) :=
  .seq (initial q p _ room) ((batch u w (blocks p u)).project (fun b =>
    ((address hu b.1).1,(address hu b.1).2,b.2)))

theorem program_cost (q p u w : ℕ) (hu : 0 < u) (room : p+width u w (blocks p u) ≤ q) :
    (program q p u w hu room).gates ≤ (q+gateBudget q)+blocks p u*price u q := by
  change (initial q p _ room).gates + ((batch u w (blocks p u)).project _).gates ≤ _
  rw [Block.gates_project]
  exact Nat.add_le_add (initial_cost ..) (PermissionDecoderCircuit.cost _ _ _ _ (by omega))

theorem program_run (q p u w a : ℕ) (hu : 0 < u) (room : p+width u w (blocks p u) ≤ q)
    (pos : 0 < a) (legal : 2^p ∣ a-1) (i : Fin p) (j : Fin w) :
    (program q p u w hu room).run (enc q a) (i,j) = enc w ((((a-1)/2^p).testBit i.val).toNat : ℤ) j := by
  change (batch _ _ _).run ((initial _ _ _ _).run _) _ = _
  rw [initial_run q p _ a room pos legal,PermissionDecoderCircuit.run]
  have ar : u*(address hu i).1.val + (address hu i).2.val = i.val :=
    (Nat.add_comm ..).trans (Nat.mod_add_div i.val u)
  simp only [ar]

variable {N K : ℕ} {S R : Type} [CommRing S] [CommRing R]
  (root : Fin N) (seed : HCPermissions.P (K := K) (HCSwitch.loopless N) → Bool)

theorem original (large : 2 ≤ N) (copies : 0 < K)
    (G : NativeShadow.Frozen S (PermissionBudget.Net (R := R) root seed))
    (mesh : 2*G.u ≤ G.a) (t : G.Point)
    (index : CopyCuts.Port N K ≃ Fin (PermissionBudget.width N K)) :
    let p := PermissionBudget.width N K
    let w := PermissionBudget.vars (K := K) root + 1
    let q := G.index (PermissionBudget.vars (K := K) root) t + 1
    let owner := PermissionBudget.owner root seed G t
    ∃ room : p + width G.u w (blocks p G.u) ≤ q,
      (program q p G.u w G.hu room).gates ≤ q + gateBudget q + blocks p G.u*price G.u q ∧
      ∀ (x : CopyCuts.Port N K → Bool) (pin : CopyCuts.Port N K) (j : Fin w),
        (program q p G.u w G.hu room).run (enc q ((high q index owner x).val:ℤ)) (index pin,j) =
          enc w ((x pin).toNat:ℤ) j := by
  let p := PermissionBudget.width N K
  let w := PermissionBudget.vars (K := K) root + 1
  let q := G.index (PermissionBudget.vars (K := K) root) t + 1
  let own := PermissionBudget.owner root seed G t
  have fee := PermissionBudget.room root seed G mesh t
  change 2*p ≤ w ∧ w+loss p G.u ≤ q at fee
  have room : p+width G.u w (blocks p G.u) ≤ q := by
    rw [width_eq]; dsimp only [loss,cap] at fee ⊢; omega
  have low : 2*p ≤ q := by omega
  have pins : 0 < p := by
    change 0 < PhysicalCells.P (N:=N) (K:=K)
    rw [PhysicalCells.pin_dimension,PhysicalCells.edge_dimension]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) copies
  refine ⟨room,program_cost q p G.u w G.hu room,?_⟩
  intro x b j
  have pos := PermissionDecoder.positive low pins index own x
  have leg := (quotient q low pins index own x).1
  have bit := PermissionDecoder.digit low pins index own x b
  exact (program_run q p G.u w _ G.hu room pos leg (index b) j).trans (by rw [←bit];rfl)

#print axioms initial_run
#print axioms program_cost
#print axioms program_run
#print axioms original

end Paper7.PermissionPhysicalDecoder
