import Paper7.DNNFOriginalSparseCell

/-! A uniform bank of w sparse coordinates. The circuit accepts the raw
address fields, in any order and with unrestricted repetitions. It produces
the existing canonical bag enumeration, including explicit validity and
zero padding, without scanning the entire declared variable universe. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile OrdinaryFile.Writer BitStream WordSimulation

abbrev Bank (a w : ℕ) := Fin w × Port a

def bankPins {V : Type} {m w : ℕ} (e : V ≃ Fin m) (xs : List V) : Bank (addressWidth m) w → Bool :=
  fun z => pins e xs[z.1.val]? z.2

def putBlock (a : ℕ) : (w : ℕ) → Block (Port a ⊕ Bank a w) (Bank a w)
  | 0 => .wire (fun z => Fin.elim0 z.1)
  | w+1 =>
    let cell := (splitBlock a).reindex (Sum.elim Sum.inl (fun p => .inr (0,p)))
    cell.thread ((Block.fork (.wire (fun p => Sum.inr (Sum.inl p)))
      ((putBlock a w).reindex (Sum.elim (fun p => Sum.inr (Sum.inr p))
        (fun z => .inl (.inr (z.1.succ,z.2)))))).project
      (fun z => Fin.cases (.inl z.2) (fun i => .inr (i,z.2)) z.1))

theorem putBlock_cost (a w : ℕ) : (putBlock a w).gates≤w*(23*a+8) := by
  induction w with
  | zero => simp [putBlock,Block.gates]
  | succ w ih =>
    simp only [putBlock,Block.gates_thread,Block.gates_reindex,Block.gates_project,Block.gates,zero_add,Nat.succ_mul w]
    have := splitBlock_cost a
    omega

theorem putBlock_value {V : Type} {m : ℕ} (e : V ≃ Fin m) (w : ℕ) (incoming : Option V) (xs : List V)
    (sorted : xs.Pairwise (before e)) (i : Fin w) (p : Port (addressWidth m)) :
    (putBlock _ w).run (Sum.elim (pins e incoming) (bankPins e xs)) (i,p) = bankPins e (feed e incoming xs) (i,p) := by
  induction w generalizing xs incoming with
  | zero => exact Fin.elim0 i
  | succ w ih =>
    let v : Port (addressWidth m) ⊕ Bank (addressWidth m) (w+1) → Bool := Sum.elim (pins e incoming) (bankPins e xs)
    let split := splitCell e incoming xs.head?
    have envEq : v ∘ Sum.elim Sum.inl (fun p => Sum.inr (0,p)) = Sum.elim (pins e incoming) (pins e xs.head?) := by
      funext z
      cases z with
      | inl => rfl
      | inr p => simp [v,bankPins,List.head?_eq_getElem?]
    have sEq : (splitBlock _).run (v ∘ Sum.elim Sum.inl (fun p => Sum.inr (0,p))) =
        Sum.elim (pins e split.1) (pins e split.2) := by rw [envEq,splitBlock_correct]
    let env := Sum.elim v (Sum.elim (pins e split.1) (pins e split.2))
    have tailEq : env ∘ Sum.elim (fun p => Sum.inr (Sum.inr p))
        (fun z : Bank (addressWidth m) w => .inl (.inr (z.1.succ,z.2))) =
        Sum.elim (pins e split.2) (bankPins e xs.tail) := by
      funext z
      cases z with
      | inl => rfl
      | inr z => simp [env,v,bankPins]
    have hs : xs.tail.Pairwise (before e) := sorted.sublist (List.tail_sublist xs)
    change (putBlock _ (w+1)).run v (i,p) = _
    simp only [putBlock,Block.run_thread,Block.run_reindex,sEq,Block.run_project]
    refine Fin.cases ?_ (fun j => ?_) i
    · change pins e split.1 p = pins e (feed e incoming xs)[0]? p
      rw [←List.head?_eq_getElem?,split_head]
    · change (putBlock _ w).run (env ∘ _) (j,p) = _
      rw [tailEq,ih split.2 xs.tail hs]
      simp [bankPins,←List.getElem?_tail,split_tail e incoming xs sorted,split]

def sortBlock (a w : ℕ) : (q : ℕ) → Block (Fin q × Fin a) (Bank a w)
  | 0 => (Block.constant false).project (fun _ => ())
  | q+1 => .seq (Block.fork (oneWord a (.constant true) (fun j => .input (0,j)))
      ((sortBlock a w q).reindex (fun z => (z.1.succ,z.2)))) (putBlock a w)

theorem sortBlock_cost (a w q : ℕ) : (sortBlock a w q).gates ≤ 1+q*(1+w*(23*a+8)) := by
  induction q with
  | zero => simp [sortBlock,Block.gates]
  | succ q ih =>
    simp only [sortBlock,Block.gates,Block.gates_reindex,oneWord,Block.gates_project,Block.gates_vector,
      Block.gates_input,Finset.sum_const_zero,add_zero,Nat.succ_mul q]
    have := putBlock_cost a w
    omega

def rawPins {V : Type} {m q : ℕ} (e : V ≃ Fin m) (names : Fin q→V) : Fin q × Fin (addressWidth m)→Bool :=
  fun z => addressBits (e (names z.1)) z.2

theorem sortBlock_value {V : Type} {m : ℕ} (e : V ≃ Fin m) (w q : ℕ) (names : Fin q→V) :
    (sortBlock (addressWidth m) w q).run (rawPins e names) = bankPins e (sort e (List.ofFn names)) := by
  induction q with
  | zero =>
    funext z
    rcases z with ⟨i,(_|j)⟩ <;> simp [sortBlock,bankPins,sort,Block.run,pins,wordValue]
  | succ q ih =>
    let rest := sort e (List.ofFn (fun i : Fin q => names i.succ))
    have first : (oneWord (addressWidth m) (.constant true) (fun j => .input (0,j))).run (rawPins e names) =
        pins e (some (names 0)) := by
      funext p
      cases p <;> simp [oneWord,Block.run,pins,wordValue,rawPins,addressBits]
    have tail : (sortBlock (addressWidth m) w q).run (rawPins e names ∘ (fun z => (z.1.succ,z.2))) =
        (bankPins e rest : Bank (addressWidth m) w→Bool) := ih (fun u => names u.succ)
    funext z
    obtain ⟨i,p⟩ := z
    simp only [sortBlock,Block.run,Block.run_reindex,first,tail,List.ofFn_succ,sort]
    exact putBlock_value e w (some (names 0)) rest (sort_sorted e _) i p

theorem sparse_coordinates {V : Type} [DecidableEq V] {m : ℕ} (e : V ≃ Fin m) (w : ℕ) (raw : List V) :
    (sortBlock (addressWidth m) w raw.length).run (rawPins e raw.get) =
      bankPins e (Coordinates.listing e raw.toFinset).values := by
  rw [sortBlock_value,List.ofFn_get,sort_listing]

theorem coordinate_digit {V : Type} [DecidableEq V] {m w : ℕ} (e : V ≃ Fin m) (raw : List V)
    (j : Fin w) (fit : j.val<raw.toFinset.card) (h : Fin (addressWidth m)) :
    (sortBlock (addressWidth m) w raw.length).run (rawPins e raw.get) (j,.bit h) =
      (e (Coordinates.enumerate e raw.toFinset ⟨j.val,fit⟩).val).val.testBit h.val := by
  rw [sparse_coordinates]
  have index : j.val<(Coordinates.listing e raw.toFinset).values.length := by rw [Coordinates.list_length]; exact fit
  simp only [bankPins,List.getElem?_eq_getElem index,pins,wordValue]
  rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.sparse_coordinates
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.coordinate_digit
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.sortBlock_cost
