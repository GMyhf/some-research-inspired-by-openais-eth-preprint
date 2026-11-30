import Paper7.DNNFOriginalSparseDifference

/-! Every intermediate bag and forget-name field of the fixed ordinary
bridge. A public prefix of the compact difference is removed from the
original child bag. After the difference ends all further steps pass. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile OrdinaryFile.Writer BitStream WordSimulation Finset
variable {V : Type} [DecidableEq V] {m : ℕ}

def takeBank (a w h : ℕ) : Block (Bank a w) (Bank a w) :=
  (Block.constant false).retain.project (fun z => if z.1.val<h then .inl z else .inr ())

omit [DecidableEq V] in
theorem takeBank_value (e : V ≃ Fin m) (w h : ℕ) (xs : List V) :
    (takeBank (addressWidth m) w h).run (bankPins e xs) = bankPins e (xs.take h) := by
  funext z
  obtain ⟨i,p⟩ := z
  by_cases hi : i.val<h
  · simp [takeBank,bankPins,hi]
  · cases p <;> simp [takeBank,bankPins,hi,Block.run,pins,wordValue]

def remainder (a w h : ℕ) : Block ((Bank a w ⊕ Bank a w) ⊕ Bank a w) (Bank a w) :=
  .seq (.fork (.wire (fun p => Sum.inl (Sum.inl p))) ((takeBank a w h).reindex Sum.inr)) (difference a w)

def edgeBlock (a w : ℕ) : Block (Bank a w ⊕ Bank a w) ((Fin (w+1) × Bank a w) ⊕ Bank a w) :=
  (difference a w).thread (.fork (Bitonic.bank (w+1) (fun h => remainder a w h.val)) (.wire Sum.inr))

def diffNames (e : V ≃ Fin m) (C P : Finset V) := (Coordinates.listing e (C \ P)).values

theorem edge_names (e : V ≃ Fin m) (w : ℕ) (C P : Finset V) (cfit : C.card≤w) (pfit : P.card≤w) :
    let v := Sum.elim (bankPins e (Coordinates.listing e C).values) (bankPins e (Coordinates.listing e P).values)
    ∀ p : Bank (addressWidth m) w,(edgeBlock (addressWidth m) w).run v (.inr p) = bankPins e (diffNames e C P) p := by
  intro v p
  change (difference (addressWidth m) w).run v p=_
  have H := difference_value e w (Coordinates.listing e C).values (Coordinates.listing e P).values
    (by simpa [Coordinates.list_length] using cfit) (by simpa [Coordinates.list_length] using pfit)
  rw [Coordinates.list_finset,Coordinates.list_finset] at H
  exact congrFun H p

theorem edge_bag (e : V ≃ Fin m) (w : ℕ) (C P : Finset V) (cfit : C.card≤w) (pfit : P.card≤w)
    (h : Fin (w+1)) (p : Bank (addressWidth m) w) :
    let v := Sum.elim (bankPins e (Coordinates.listing e C).values) (bankPins e (Coordinates.listing e P).values)
    (edgeBlock (addressWidth m) w).run v (.inl (h,p)) =
      bankPins e (Coordinates.listing e (C \ ((diffNames e C P).take h.val).toFinset)).values p := by
  intro v
  let D := diffNames e C P
  have E : (difference (addressWidth m) w).run v = bankPins e D := funext (edge_names e w C P cfit pfit)
  change (Bitonic.bank _ _).run (Sum.elim v ((difference (addressWidth m) w).run v)) (h,p) = _
  rw [E,Bitonic.bank_run]
  change (difference (addressWidth m) w).run (Sum.elim (bankPins e (Coordinates.listing e C).values)
    ((takeBank (addressWidth m) w h.val).run (bankPins e D))) p = _
  rw [takeBank_value]
  have H := difference_value e w (Coordinates.listing e C).values (D.take h.val)
    ((Coordinates.list_length e _).le.trans cfit) ((List.length_take_le _ _).trans (Nat.le_of_lt_succ h.isLt))
  rw [Coordinates.list_finset] at H
  exact congrFun H p

def partialBridge (e : V ≃ Fin m) (P : Finset V) (t : Binary V) (h : ℕ) :=
  let D := diffNames e t.bag P
  waitPass (h-D.length) (Binary.drops (D.take h) t)

theorem partial_bag (e : V ≃ Fin m) (P : Finset V) (t : Binary V) (h : ℕ) :
    (partialBridge e P t h).bag = t.bag \ ((diffNames e t.bag P).take h).toFinset := by
  rw [partialBridge,wait_bag,(Binary.drops_shape ..).1]

theorem partial_end (e : V ≃ Fin m) (w : ℕ) (P : Finset V) (t : Binary V) (width : t.bag.card≤w) :
    Binary.pass P (partialBridge e P t w) = paddedBridge e w P t := by
  have L : (diffNames e t.bag P).length≤w := (Coordinates.list_length e _).le.trans ((card_le_card sdiff_subset).trans width)
  dsimp only [partialBridge]
  rw [List.take_of_length_le L]
  rfl

def diffPrice (a w : ℕ) := w*(w*(2*a+3)+2)+w*a + (1+w*(w*(23*a+8)))

theorem edgeBlock_cost (a w : ℕ) :
    (edgeBlock a w).gates ≤ diffPrice a w + (w+1)*(1+diffPrice a w) := by
  have d := difference_cost a w
  change (difference a w).gates≤diffPrice a w at d
  simp only [edgeBlock,Block.gates_thread,Block.gates,Bitonic.bank_gates,add_zero]
  apply Nat.add_le_add d
  calc
    _ ≤ ∑ _h : Fin (w+1), (1+diffPrice a w) := Finset.sum_le_sum (fun h _ => by
      simpa [remainder,takeBank,Block.gates] using Nat.add_le_add_left d 1)
    _ = _ := by simp

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.edge_bag
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.partial_end
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.edgeBlock_cost
