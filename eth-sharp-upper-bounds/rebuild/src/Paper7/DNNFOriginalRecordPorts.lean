import Paper7.DNNFOriginalLayout

/-! Normalized record fields and final assembly on the static postorder
layout. All child-address bits and root-address bits are obtained from
the original tree postorder; a supplied gate address is unnecessary. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile.Writer BitStream WordSimulation
variable {V I : Type} [DecidableEq V] {m w : ℕ}

inductive RecordPin (a w : ℕ) where
  | coordinate (p : Bank a w)
  | kind (k : Kind)
  | label (j : Fin a)
  | allowed (r : Fin (2^w))

def recordKind : Binary V→Kind
  | .leaf _ => .leaf | .pass .. => .pass | .forget .. => .forget | .join .. => .join

def recordName {V : Type} {m : ℕ} (e : V ≃ Fin m) : Binary V → Fin (addressWidth m) → Bool
  | .forget x _,j => addressBits (e x) j
  | _,_ => false

def rowAssignment (e : V ≃ Fin m) (C : Finset V) (r : Fin (2^w)) (x : C) :=
  r.val.testBit ((Coordinates.enumerate e C).symm x).val

def recordPins (e : V ≃ Fin m) (w : ℕ) (t : Binary V) : RecordPin (addressWidth m) w→Bool
  | .coordinate p => bankPins e (Coordinates.listing e t.bag).values p
  | .kind k => decide (recordKind t=k)
  | .label j => recordName e t j
  | .allowed r => decide (rowAssignment e t.bag r ∈ Binary.labelRows t)

theorem coord_present (e : V ≃ Fin m) (C : Finset V) (i : Fin w) :
    bankPins e (Coordinates.listing e C).values (i,.present) = decide (i.val<C.card) := by
  by_cases fit : i.val < C.card
  · have H : i.val < (Coordinates.listing e C).values.length := by rw [Coordinates.list_length]; exact fit
    simp [bankPins,pins,List.getElem?_eq_getElem H,fit]
  · have H : (Coordinates.listing e C).values.length ≤ i.val := by rw [Coordinates.list_length]; omega
    simp [bankPins,pins,List.getElem?_eq_none H,fit]

theorem coord_key (e : V ≃ Fin m) (C : Finset V) (i : Fin w) (j : Fin (addressWidth m)) :
    bankPins e (Coordinates.listing e C).values (i,.bit j) =
      if fit : i.val<C.card then addressBits (e (Coordinates.enumerate e C ⟨i.val,fit⟩).val) j else false := by
  by_cases fit : i.val<C.card
  · have idx : i.val<(Coordinates.listing e C).values.length := by rw [Coordinates.list_length]; exact fit
    rw [dif_pos fit]
    simp only [bankPins,List.getElem?_eq_getElem idx,pins,wordValue]
    rfl
  · have idx : (Coordinates.listing e C).values.length ≤ i.val := by rw [Coordinates.list_length]; omega
    simp [bankPins,List.getElem?_eq_none idx,pins,wordValue,fit]

theorem ordered_decode (e : V ≃ Fin m) (t : Binary V) (hw : ∀ i,((Binary.orderedRecords e t).bag i).card≤w)
    (i : Fin t.size) (r : Fin (2^w)) :
    (Binary.orderedRecords e t).decode hw i r = rowAssignment e (t.nodeAt i).bag r := by
  let T := Binary.orderedRecords e t
  funext x
  have H := decode_digit T hw i r ((T.enumerate i).symm x)
  rw [Equiv.apply_symm_apply] at H
  exact H

omit [DecidableEq V] in
theorem generated_kind {J : Type} (t : Binary V) (take : (j:t.Occ)→t.code j<t.code t.top→J) :
    kindOf (Binary.generate t take) = recordKind t := by cases t <;> rfl

omit [DecidableEq V] in
theorem generated_name {J : Type} (e : V ≃ Fin m) (t : Binary V) (take : (j:t.Occ)→t.code j<t.code t.top→J)
    (j : Fin (addressWidth m)) :
    (match Binary.generate t take with | .forget x _ => addressBits (e x) j | _ => false) = recordName e t j := by
  cases t <;> rfl

def addressInfo (layout : Layout) {a w : ℕ} : NicePin a layout.count w →
    (Fin layout.count × RecordPin a w) ⊕ Bool
  | .used i j => .inl (i,.coordinate (j,.present))
  | .key i j h => .inl (i,.coordinate (j,.bit h))
  | .kind i k => .inl (i,.kind k)
  | .label i j => .inl (i,.label j)
  | .allowed i k => .inl (i,.allowed k)
  | .child i b j => .inr (((layout.atIndex i.val).delta b).elim false (fun off => (i.val-off).testBit j.val))
  | .root j => .inr ((layout.count-1).testBit j.val)

def assemble (layout : Layout) {a w : ℕ} (records : Block I (Fin layout.count × RecordPin a w)) : Block I (NicePin a layout.count w) :=
  (Block.fork records (Block.fork (.constant false) (.constant true))).project (fun p =>
    match addressInfo layout p with
    | .inl z => .inl z
    | .inr b => .inr (if b then .inr () else .inl ()))

theorem assemble_cost (layout : Layout) {a w : ℕ} (records : Block I (Fin layout.count × RecordPin a w)) :
    (assemble layout records).gates = records.gates+2 := by simp [assemble,Block.gates]

theorem convertPin {a w N M : ℕ} (eq : N=M) (z : NicePin a N w) :
    cast (congrArg (fun n => NicePin a n w) eq) z =
      (match z with
      | .used i j => .used (i.cast eq) j
      | .key i j h => .key (i.cast eq) j h
      | .kind i k => .kind (i.cast eq) k
      | .label i j => .label (i.cast eq) j
      | .allowed i k => .allowed (i.cast eq) k
      | .child i b j => .child (i.cast eq) b (j.cast (congrArg addressWidth eq))
      | .root j => .root (j.cast (congrArg addressWidth eq))) := by cases eq; cases z <;> rfl

theorem constant_choose (v : Bool) : Sum.elim (fun _ : Unit => false) (fun _ : Unit => true)
    (if v then .inr () else .inl ()) = v := by cases v <;> rfl

theorem assemble_value (e : V ≃ Fin m) (w : ℕ) (t : Binary V) (hw : ∀ i,((Binary.orderedRecords e t).bag i).card≤w)
    (records : Block I (Fin (skeleton t).count × RecordPin (addressWidth m) w)) (v : I→Bool)
    (fields : ∀ (i : Fin (skeleton t).count) p, records.run v (i,p) = recordPins e w (t.nodeAt (i.cast (skeleton_count t))) p)
    (p : NicePin (addressWidth m) (skeleton t).count w) :
    (assemble (skeleton t) records).run v p =
      nicePins e (Binary.orderedRecords e t) hw (cast (congrArg (fun N => NicePin (addressWidth m) N w) (skeleton_count t)) p) := by
  rw [convertPin]
  cases p with
  | used i j => exact (fields _ _).trans (coord_present ..)
  | key i j h => exact (fields _ _).trans (coord_key ..)
  | kind i k =>
    let j := i.cast (skeleton_count t)
    change records.run v (i,.kind k) = decide (kindOf (Binary.generate (t.nodeAt j) (t.childAt j))=k)
    rw [fields,generated_kind]
    rfl
  | label i j =>
    let k := i.cast (skeleton_count t)
    have L := generated_name e (t.nodeAt k) (t.childAt k) j
    simp only [assemble,Block.run_project,addressInfo,Block.run,Sum.elim_inl,nicePins,fields,recordPins]
    cases stage : (Binary.orderedRecords e t).step k <;>
      (change (t.nodeAt k).generate (t.childAt k) = _ at stage;
       simpa [k,stage,Binary.orderedRecords,addressBits] using L.symm)
  | allowed i k =>
    change records.run v (i,.allowed k) = decide (_∈_)
    rw [fields,ordered_decode]
    rfl
  | child i b j =>
    let k := i.cast (skeleton_count t)
    have H := indexed_child e t k b
    cases eq : stepChild (i := k) ((Binary.orderedRecords e t).step k) b with
    | none =>
      rw [eq] at H
      cases delta : ((skeleton t).atIndex i.val).delta b with
      | none => simp [assemble,addressInfo,delta,Block.run,nicePins,eq,k] at *
      | some d => simp [delta,k] at H
    | some c =>
      rw [eq] at H
      cases delta : ((skeleton t).atIndex i.val).delta b with
      | none => simp [delta,k] at H
      | some d =>
        have val : c.val=i.val-d := by simpa [delta,k] using H
        simp [assemble,addressInfo,delta,Block.run,nicePins,eq,addressBits,val,k,constant_choose]
  | root j =>
    have T := t.code_top
    have root : (Binary.orderedRecords e t).root.val = (skeleton t).count-1 := by change t.code t.top=_; rw [skeleton_count]; omega
    simp [assemble,addressInfo,Block.run,nicePins,addressBits,root,constant_choose]

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.assemble_value
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.assemble_cost
