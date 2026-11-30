import Paper7.DNNFOriginalCoordinates

/-! Gate records addressed by the direct postorder scan with no inversion
of a bijectivity proof in the data. Coordinates are listed in input order. -/
namespace Paper7.DNNF.OrdinaryTree.Binary

variable {V : Type} [DecidableEq V] {m : ℕ}

def nodeAt (t : Binary V) (i : Fin t.size) := t.sub (lookup t i.val).1

omit [DecidableEq V] in
theorem nodeAt_root (t : Binary V) : nodeAt t (t.number t.top) = t := by
  change t.sub (lookup t (t.number t.top).val).1 = t
  have eq : (lookup t (t.number t.top).val).1 = t.top := t.code_injective
    (lookup_code t _ (t.code_lt t.top))
  rw [eq,top_sub]

def childAt (t : Binary V) (i : Fin t.size) (j : (t.nodeAt i).Occ)
    (sm : (t.nodeAt i).code j < (t.nodeAt i).code (t.nodeAt i).top) : Fin i.val :=
  let pos := (lookup t i.val).1
  ⟨(rawCode t (t.put pos j)).1,by
    obtain ⟨k,shift⟩ := interval t pos
    have low := shift j
    have high := shift (t.sub pos).top
    rw [put_top] at high
    have ix : t.code pos = i.val := lookup_code t i.val i.isLt
    rw [(raw_code _ _).1]
    change (t.sub pos).code j < (t.sub pos).code (t.sub pos).top at sm
    omega⟩

omit [DecidableEq V] in
theorem childAt_node (t : Binary V) (i : Fin t.size) (j : (t.nodeAt i).Occ) (sm) :
    nodeAt t (down i (childAt t i j sm)) = (t.nodeAt i).sub j := by
  let pos := (lookup t i.val).1
  let k := down i (t.childAt i j sm)
  have eq : (lookup t k.val).1 = t.put pos j := by
    apply t.code_injective
    rw [lookup_code _ _ k.isLt]
    exact (raw_code t (t.put pos j)).1
  exact (congrArg t.sub eq).trans (put_sub _ _ _)

def orderedRecords (e : V ≃ Fin m) (t : Binary V) : Nice V t.size where
  bag i := (nodeAt t i).bag
  rows i := labelRows (nodeAt t i)
  enumerate i := Coordinates.enumerate e (nodeAt t i).bag
  step i := generate (nodeAt t i) (childAt t i)
  root := t.number t.top

theorem ordered_owned (e : V ≃ Fin m) (t : Binary V) (i : Fin t.size) :
    (orderedRecords e t).owned i = (nodeAt t i).owned := by
  rw [Nice.owned.eq_1]
  apply owns_step
  intro j sm
  let k := t.childAt i j sm
  exact (ordered_owned e t (down i k)).trans
    (congrArg Binary.owned (childAt_node t i j sm))
termination_by i.val
decreasing_by exact k.isLt

theorem ordered_actual (e : V ≃ Fin m) (t : Binary V) (z : V → Bool) (i : Fin t.size) :
    (orderedRecords e t).actual z i ↔ (nodeAt t i).holds z := by
  rw [Nice.actual.eq_1]
  apply accepts_step
  intro j sm
  let k := t.childAt i j sm
  rw [ordered_actual e t z (down i k),childAt_node]
termination_by i.val
decreasing_by exact k.isLt

theorem ordered_valid (e : V ≃ Fin m) (t : Binary V) (h : t.valid) :
    (orderedRecords e t).Valid := by
  intro i
  let T := orderedRecords e t
  have good : localOK (T.bag i) (T.step i) (fun j => T.bag (down i j))
      (fun j => T.owned (down i j)) := by
    apply valid_step
    · intro j sm
      change (t.nodeAt (down i (t.childAt i j sm))).bag = _
      rw [childAt_node]
    · intro j sm
      rw [ordered_owned,childAt_node]
    · exact sub_valid t _ h
  dsimp only [T] at good
  cases step : (orderedRecords e t).step i <;> simp only [step,localOK] at good <;> exact good

theorem ordered_bounded (e : V ≃ Fin m) (t : Binary V) (w : ℕ) (hw : t.bounded w)
    (i : Fin t.size) : ((orderedRecords e t).bag i).card ≤ w :=
  bounded_root _ _ (sub_bounded t _ w hw)

end Paper7.DNNF.OrdinaryTree.Binary

#print axioms Paper7.DNNF.OrdinaryTree.Binary.childAt_node
#print axioms Paper7.DNNF.OrdinaryTree.Binary.ordered_actual
#print axioms Paper7.DNNF.OrdinaryTree.Binary.ordered_valid
