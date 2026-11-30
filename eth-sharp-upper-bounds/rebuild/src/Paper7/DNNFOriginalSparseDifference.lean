import Paper7.DNNFOriginalPaddedBridge

/-! Physical bag difference and compaction for an ordinary tree edge.
The child and parent name banks include their validity flags. The result
is the precise ordered list used by the existing forget normalizer. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile OrdinaryFile.Writer BitStream WordSimulation
variable {I V : Type} {m a : ℕ}

def optionalSort (a w : ℕ) : (q : ℕ) → Block (Bank a q) (Bank a w)
  | 0 => (Block.constant false).project (fun _ => ())
  | q+1 => .seq (.fork (.wire (fun p => (0,p))) ((optionalSort a w q).reindex (fun z => (z.1.succ,z.2)))) (putBlock a w)

theorem optionalSort_cost (a w q : ℕ) : (optionalSort a w q).gates ≤ 1+q*(w*(23*a+8)) := by
  induction q with
  | zero => simp [optionalSort,Block.gates]
  | succ q ih =>
    simp only [optionalSort,Block.gates,Block.gates_reindex,zero_add,Nat.succ_mul q]
    have := putBlock_cost a w
    omega

theorem optionalSort_value (e : V ≃ Fin m) (w q : ℕ) (inputs : Fin q→Option V) :
    (optionalSort (addressWidth m) w q).run (fun z => pins e (inputs z.1) z.2) =
      bankPins e (sort e ((List.ofFn inputs).filterMap id)) := by
  induction q with
  | zero => funext ⟨i,p⟩; cases p <;> simp [optionalSort,bankPins,sort,Block.run,pins,wordValue]
  | succ q ih =>
    let rest := sort e ((List.ofFn (fun i : Fin q => inputs i.succ)).filterMap id)
    have tail := ih (fun i : Fin q => inputs i.succ)
    funext ⟨i,p⟩
    change (putBlock _ w).run (Sum.elim (pins e (inputs 0))
      ((optionalSort _ w q).run (fun z => pins e (inputs z.1.succ) z.2))) (i,p) = _
    rw [tail]
    have H := putBlock_value e w (inputs 0) rest (sort_sorted _ _) i p
    rw [List.ofFn_succ]
    cases c : inputs 0 <;> simpa [feed,rest,c,sort] using H

def presentIn {I : Type} (a w : ℕ) (query : Fin a→I) (rows : Bank a w→I) :=
  anyG (fun j => Block.combine (· && ·) (.input (rows (j,.present)))
    (Block.equal a query (fun h => rows (j,.bit h)))) (List.finRange w)

theorem presentIn_cost (a w : ℕ) (query : Fin a→I) (rows : Bank a w→I) :
    (presentIn a w query rows).gates=w*(2*a+3)+1 := by
  rw [presentIn,anyG_cost _ _ (2*a+2) (fun _ => by simp),List.length_finRange]

theorem presentIn_value (e : V ≃ Fin m) [DecidableEq V] (w : ℕ) (x : V) (ys : List V) (fit : ys.length≤w)
    (query : Fin (addressWidth m)→I) (rows : Bank (addressWidth m) w→I) (v : I→Bool)
    (name : ∀ j,v (query j)=addressBits (e x) j) (bank : ∀ p,v (rows p)=bankPins e ys p) :
    (presentIn _ w query rows).run v () = decide (x∈ys) := by
  apply Bool.eq_iff_iff.mpr
  simp only [presentIn,anyG_run,List.any_eq_true,List.mem_finRange,true_and,Block.run_combine,
    Bool.and_eq_true,Block.run_input,Block.run_equal,decide_eq_true_eq,bank,name]
  constructor
  · rintro ⟨j,active,eq⟩
    cases cell : ys[j.val]? with
    | none => simp [bankPins,cell,pins] at active
    | some z =>
      have Z : e x=e z := addressBits_inj m (funext (fun k => (eq k).trans (by simp [bankPins,cell,pins,wordValue,addressBits])))
      exact (e.injective Z).symm ▸ List.mem_of_getElem? cell
  · intro mem
    obtain ⟨j,cell⟩ := List.getElem?_of_mem mem
    have h := (List.getElem?_eq_some_iff.mp cell).1
    exact ⟨⟨j,h.trans_le fit⟩,by simp [bankPins,cell,pins],by simp [bankPins,cell,pins,wordValue,addressBits]⟩

def surviving {a w : ℕ} (i : Fin w) : Block (Bank a w ⊕ Bank a w) Unit :=
  Block.combine (fun live found => live && !found) (.input (.inl (i,.present)))
    (presentIn a w (fun j => .inl (i,.bit j)) Sum.inr)

def maskedWords (a w : ℕ) : Block (Bank a w ⊕ Bank a w) (Bank a w) :=
  (Block.vector w (fun i => surviving (a := a) i)).thread
    (Bitonic.bank w (fun i => oneWord a (.input (.inr i))
      (fun j => .binary (· && ·) (.inr i) (.inl (.inl (i,.bit j))))))

def eraseIf [DecidableEq V] (ys : List V) : Option V→Option V
  | none => none | some x => if x∈ys then none else some x

theorem masked_value (e : V ≃ Fin m) [DecidableEq V] (w : ℕ) (xs ys : List V) (fit : ys.length≤w) :
    (maskedWords (addressWidth m) w).run (Sum.elim (bankPins e xs) (bankPins e ys)) =
      (fun z : Bank (addressWidth m) w => pins e (eraseIf ys xs[z.1.val]?) z.2) := by
  let v : Bank (addressWidth m) w ⊕ Bank (addressWidth m) w→Bool := Sum.elim (bankPins e xs) (bankPins e ys)
  have live (i : Fin w) : (surviving i).run v () = (eraseIf ys xs[i.val]?).isSome := by
    cases cell : xs[i.val]? with
    | none => simp [surviving,v,bankPins,pins,cell,eraseIf]
    | some x =>
      have M := presentIn_value e w x ys fit (fun j => Sum.inl (i,.bit j)) Sum.inr v
        (fun j => by simp [v,bankPins,pins,cell,wordValue,addressBits]) (fun _ => rfl)
      simp only [surviving,Block.run_combine,Block.run_input,M]
      change (pins e xs[i.val]? .present && _) = _
      by_cases mem : x∈ys <;> simp [cell,pins,eraseIf,mem]
  funext z
  obtain ⟨i,p⟩ := z
  change (maskedWords _ w).run v (i,p) = _
  simp only [maskedWords,Block.run_thread,Bitonic.bank_run,oneWord,Block.run_project]
  cases p with
  | present => exact (Block.run_vector ..).trans (live i)
  | bit h =>
    simp only [Block.run,Sum.elim_inr,Block.run_vector,Sum.elim_inl,live]
    cases cell : xs[i.val]? with
    | none => simp [eraseIf,pins,wordValue]
    | some x => by_cases mem : x∈ys <;> simp [v,bankPins,cell,eraseIf,pins,wordValue,mem]

theorem masked_cost (a w : ℕ) : (maskedWords a w).gates = w*(w*(2*a+3)+2)+w*a := by
  simp [maskedWords,surviving,presentIn_cost,oneWord,Bitonic.bank_gates,Block.gates]

def difference (a w : ℕ) := Block.seq (maskedWords a w) (optionalSort a w w)

theorem collected [DecidableEq V] (w : ℕ) (xs ys : List V) (fit : xs.length≤w) :
    (List.ofFn (fun i : Fin w => eraseIf ys xs[i.val]?)).filterMap id = xs.filter (fun x => decide (x∉ys)) := by
  induction xs generalizing w with
  | nil => simp [eraseIf,List.ofFn_const]
  | cons x xs ih =>
    cases w with
    | zero => simp at fit
    | succ w =>
      have H := ih w (by simpa using fit)
      rw [List.ofFn_succ]
      by_cases mem : x∈ys <;> simp [eraseIf,mem] at H ⊢ <;> exact H

theorem difference_value (e : V ≃ Fin m) [DecidableEq V] (w : ℕ) (xs ys : List V) (hx : xs.length≤w) (hy : ys.length≤w) :
    (difference (addressWidth m) w).run (Sum.elim (bankPins e xs) (bankPins e ys)) =
      bankPins e (Coordinates.listing e (xs.toFinset \ ys.toFinset)).values := by
  change (optionalSort _ w w).run ((maskedWords _ w).run _) = _
  rw [masked_value e w xs ys hy,optionalSort_value e w w (fun j => eraseIf ys xs[j.val]?),collected w xs ys hx,sort_listing]
  have sets : (xs.filter (fun x => decide (x∉ys))).toFinset = xs.toFinset \ ys.toFinset := by ext; simp
  rw [sets]

theorem difference_cost (a w : ℕ) : (difference a w).gates ≤ w*(w*(2*a+3)+2)+w*a + (1+w*(w*(23*a+8))) :=
  Nat.add_le_add (masked_cost ..).le (optionalSort_cost ..)

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.difference_value
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.difference_cost
