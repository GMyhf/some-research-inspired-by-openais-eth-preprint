import Paper7.DNNFOriginalBridgeRecords

/-! Compose every physical forget/identity record and the terminal pass
into one verified ordinary-source edge plan. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile.Writer BitStream WordSimulation
variable {I V : Type} [DecidableEq V] {m a w : ℕ}

theorem pass_value (e : V ≃ Fin m) (v : I→Bool) (C : Finset V) (q : Binary V)
    (c : Block I (Bank (addressWidth m) w)) (ok : c.run v=bankPins e (Coordinates.listing e C).values) :
    (basicRecord .pass c (allRows I w)).run v=recordPins e w (.pass C q) := by
  funext p
  rw [basic_value]
  cases p <;> simp [ok,recordPins,Binary.bag,recordKind,recordName,Binary.labelRows,allRows,Block.run]

theorem join_value (e : V ≃ Fin m) (v : I→Bool) (C : Finset V) (l q : Binary V)
    (c : Block I (Bank (addressWidth m) w)) (ok : c.run v=bankPins e (Coordinates.listing e C).values) :
    (basicRecord .join c (allRows I w)).run v=recordPins e w (.join C l q) := by
  funext p
  rw [basic_value]
  cases p <;> simp [ok,recordPins,Binary.bag,recordKind,recordName,Binary.labelRows,allRows,Block.run]

theorem leaf_value (e : V ≃ Fin m) (v : I→Bool) (b : Bag V)
    (c : Block I (Bank (addressWidth m) w)) (r : Block I (Fin (2^w)))
    (ok : c.run v=bankPins e (Coordinates.listing e b.vars).values)
    (truth : ∀ k,r.run v k=decide (rowAssignment e b.vars k ∈ b.rows)) :
    (basicRecord .leaf c r).run v=recordPins e w (.leaf b) := by
  funext p
  rw [basic_value]
  cases p <;> simp [ok,truth,recordPins,Binary.bag,recordKind,recordName,Binary.labelRows]

def slotsPlan (c p : Block I (Bank a w)) (base : RecordPlan I a w) : (n : ℕ)→n≤w→RecordPlan I a w
  | 0,_ => base
  | h+1,fit => .one (slotsPlan c p base h (by omega)) (edgeRecord ⟨h,fit⟩ c p)

def bridgePlan (c p : Block I (Bank a w)) (base : RecordPlan I a w) :=
  RecordPlan.one (slotsPlan c p base w le_rfl) (basicRecord .pass p (allRows I w))

theorem slots_realize (e : V ≃ Fin m) (v : I→Bool) (C : Binary V) (P : Finset V)
    (base : RecordPlan I (addressWidth m) w) (ok : Represents e v base C)
    (c p : Block I (Bank (addressWidth m) w))
    (cData : c.run v=bankPins e (Coordinates.listing e C.bag).values)
    (pData : p.run v=bankPins e (Coordinates.listing e P).values)
    (wc : C.bag.card≤w) (wp : P.card≤w) (h : ℕ) (fit : h≤w) :
    Represents e v (slotsPlan c p base h fit) (partialBridge e P C h) := by
  induction h with
  | zero => simpa [slotsPlan,partialBridge,waitPass,Binary.drops] using ok
  | succ h ih =>
    let j : Fin w := ⟨h,fit⟩
    have first := ih (Nat.le_of_succ_le fit)
    have row := edgeRecord_value e w C P v c p cData pData wc wp j
    change (edgeRecord j c p).run v=recordPins e w (partialBridge e P C (h+1)) at row
    rw [partial_succ] at row ⊢
    cases next : (diffNames e C.bag P)[h]? with
    | none => rw [next] at row; exact first.pass _ _ row
    | some x => rw [next] at row; exact first.forget x _ row

theorem bridge_realize (e : V ≃ Fin m) (v : I→Bool) (C : Binary V) (P : Finset V)
    (base : RecordPlan I (addressWidth m) w) (ok : Represents e v base C)
    (c p : Block I (Bank (addressWidth m) w))
    (cData : c.run v=bankPins e (Coordinates.listing e C.bag).values)
    (pData : p.run v=bankPins e (Coordinates.listing e P).values)
    (wc : C.bag.card≤w) (wp : P.card≤w) :
    Represents e v (bridgePlan c p base) (paddedBridge e w P C) := by
  rw [←partial_end e w P C wc]
  exact (slots_realize e v C P base ok c p cData pData wc wp w le_rfl).pass _ _ (pass_value e v P _ p pData)

theorem slots_cost (c p : Block I (Bank a w)) (base : RecordPlan I a w) (n : ℕ) (fit : n≤w)
    (P : ℕ) (b : base.maxCost≤P)
    (edge : c.gates+p.gates+(diffPrice a w+(w+1)*(1+diffPrice a w))+3≤P) :
    (slotsPlan c p base n fit).maxCost≤P := by
  induction n with
  | zero => exact b
  | succ n ih =>
    exact max_le (ih (Nat.le_of_succ_le fit)) ((edgeRecord_cost _ _ _).trans edge)

theorem bridge_cost (c p : Block I (Bank a w)) (base : RecordPlan I a w) (P : ℕ) (b : base.maxCost≤P)
    (edge : c.gates+p.gates+(diffPrice a w+(w+1)*(1+diffPrice a w))+3≤P) :
    (bridgePlan c p base).maxCost≤P := by
  apply max_le (slots_cost c p base w le_rfl P b edge)
  rw [basic_cost]
  change p.gates+1+2≤P
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.bridge_realize
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.bridge_cost
