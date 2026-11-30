import SharpFixedCNF
namespace SharpETH.Fixed
noncomputable section
open Classical
variable {V : Type} [Fintype V] [DecidableEq V]
def sourceCount (F : Finset (Finset (V × Bool))) : ℕ :=
  Fintype.card {a : (V→Bool) // sourceOK F a}
theorem source_count_le (F : Finset (Finset (V × Bool))) : sourceCount F ≤ 2^(Fintype.card V) := by
  unfold sourceCount
  have h : Fintype.card {a : (V→Bool) // sourceOK F a} ≤ Fintype.card (V→Bool) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simpa only [Fintype.card_fun,Fintype.card_bool] using h
abbrev PaddedWire (F : Finset (Finset (V × Bool))) := (Wire F×Bool) ⊕ Fin (Fintype.card V)

def splitOK (F : Finset (Finset (V × Bool))) (x : Wire F×Bool→Bool) : Prop :=
  (∀ i, x (i,false)=x (i,true)) ∧ graphOK F (fun i=>x (i,false))

def paddedOK (F : Finset (Finset (V × Bool))) (x : PaddedWire F→Bool) : Prop :=
  (∀ i : Fin (Fintype.card V), x (.inr i)=false) ∧ splitOK F (fun i=>x (.inl i))

def paddedCount (F : Finset (Finset (V × Bool))) : ℕ :=
  Fintype.card {x : (PaddedWire F→Bool) // paddedOK F x}

def unusedCount (F : Finset (Finset (V × Bool))) : ℕ :=
  Fintype.card {v : V // ¬Used F v}

theorem exact_original_count (F : Finset (Finset (V × Bool))) :
    sourceCount F = paddedCount F * 2^(unusedCount F) := by
  rw [sourceCount,count_unused_factor]
  unfold paddedCount unusedCount
  have ep : {x : (PaddedWire F→Bool) // paddedOK F x} ≃
      {x : (Wire F×Bool→Bool) // splitOK F x} :=
    padAssignments (Fintype.card V) (splitOK F)
  have es : {x : (Wire F×Bool→Bool) // splitOK F x} ≃
      {x : (Wire F→Bool) // graphOK F x} :=
    splitAssignments (graphOK F)
  have hp := Fintype.card_congr ep
  have hs := Fintype.card_congr es
  rw [hp,hs]

theorem source_residue_exact (F : Finset (Finset (V × Bool))) :
    (((paddedCount F : ℕ) : ZMod (2^(Fintype.card V+1))) *
      ((2^(unusedCount F) : ℕ) : ZMod (2^(Fintype.card V+1)))).val=sourceCount F := by
  rw [←Nat.cast_mul,←exact_original_count F]
  exact canonical_residue (Fintype.card V) _ _ le_rfl (source_count_le F)

theorem upper_wire_count (F : Finset (Finset (V × Bool))) (k : ℕ) (h : ∀ C : F, C.val.card ≤ k) :
    Fintype.card (PaddedWire F)≤4*(k*F.card)+Fintype.card V := by
  exact subdivided_padded_wire_bound F k h

#print axioms exact_original_count
#print axioms source_residue_exact
#print axioms upper_wire_count
end
end SharpETH.Fixed

