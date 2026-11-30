import Paper7.DNNFOriginalRecordPlan

/-! Generate the normalized row record for each individual bridge step:
the kind, optional forget label, remaining canonical bag and row-acceptance
bit all come from the same raw parent/child bank computation. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile.Writer BitStream WordSimulation
variable {V I : Type} [DecidableEq V] {m a w : ℕ}

def withSlot (t : Binary V) : Option V→Binary V
  | none => .pass t.bag t | some x => .forget x t

omit [DecidableEq V] in
theorem drops_append (xs ys : List V) (t : Binary V) : Binary.drops (xs++ys) t = Binary.drops ys (Binary.drops xs t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih (.forget x t)

theorem partial_succ (e : V ≃ Fin m) (P : Finset V) (t : Binary V) (h : ℕ) :
    partialBridge e P t (h+1)=withSlot (partialBridge e P t h) (diffNames e t.bag P)[h]? := by
  let d := diffNames e t.bag P
  change waitPass (h+1-d.length) (Binary.drops (d.take (h+1)) t) =
    withSlot (waitPass (h-d.length) (Binary.drops (d.take h) t)) d[h]?
  by_cases small : h<d.length
  · rw [List.getElem?_eq_getElem small,List.take_succ_eq_append_getElem small,drops_append]
    have H : h+1-d.length=0 := by omega
    have K : h-d.length=0 := by omega
    rw [H,K]
    rfl
  · have le : d.length≤h := Nat.le_of_not_gt small
    have H : h+1-d.length=(h-d.length)+1 := by omega
    rw [List.getElem?_eq_none le,List.take_of_length_le le,List.take_of_length_le (le.trans (Nat.le_succ _)),H]
    simp [withSlot,waitPass,wait_bag]

def basicRecord (k : Kind) (coordinates : Block I (Bank a w)) (allowed : Block I (Fin (2^w))) : Block I (RecordPin a w) :=
  (Block.fork coordinates (.fork allowed (.fork (.constant false) (.constant true)))).project (fun p =>
    match p with
    | .coordinate q => .inl q
    | .allowed r => .inr (.inl r)
    | .label _ => .inr (.inr (.inl ()))
    | .kind t => .inr (.inr (if k=t then .inr () else .inl ())))

def allRows (I : Type) (w : ℕ) : Block I (Fin (2^w)) := (Block.constant true).project (fun _ => ())

theorem basic_cost (k : Kind) (coordinates : Block I (Bank a w)) (allowed : Block I (Fin (2^w))) :
    (basicRecord k coordinates allowed).gates = coordinates.gates+allowed.gates+2 := by
  simp [basicRecord,Block.gates,Nat.add_assoc]

theorem basic_value (k : Kind) (coords : Block I (Bank a w)) (allowed : Block I (Fin (2^w))) (v : I→Bool)
    (p : RecordPin a w) : (basicRecord k coords allowed).run v p = match p with
    | .coordinate q => coords.run v q | .kind t => decide (k=t) | .label _ => false | .allowed r => allowed.run v r := by
  cases p with
  | kind t => by_cases eq : k=t <;> simp [basicRecord,Block.run,eq]
  | _ => rfl

def edgeFields {a w : ℕ} (h : Fin w) : Block ((Fin (w+1) × Bank a w) ⊕ Bank a w) (RecordPin a w) :=
  let active := Sum.inr (h,Port.present)
  (Block.fork (.binary (fun a _ => !a) active active) (.fork (.constant false) (.constant true))).retain.project
    (fun p => match p with
    | .coordinate q => .inl (.inl (h.succ,q))
    | .label j => .inl (.inr (h,.bit j))
    | .kind .forget => .inl active
    | .kind .pass => .inr (.inl ())
    | .kind _ => .inr (.inr (.inl ()))
    | .allowed _ => .inr (.inr (.inr ())))

def edgeRecord (h : Fin w) (child parent : Block I (Bank a w)) : Block I (RecordPin a w) :=
  .seq (.seq (.fork child parent) (edgeBlock a w)) (edgeFields h)

theorem edgeRecord_cost (h : Fin w) (child parent : Block I (Bank a w)) :
    (edgeRecord h child parent).gates ≤ child.gates+parent.gates+(diffPrice a w+(w+1)*(1+diffPrice a w))+3 := by
  exact Nat.add_le_add_right (Nat.add_le_add_left (edgeBlock_cost a w) (child.gates+parent.gates)) 3

theorem edgeRecord_value (e : V ≃ Fin m) (w : ℕ) (t : Binary V) (P : Finset V)
    (v : I→Bool) (child parent : Block I (Bank (addressWidth m) w))
    (childData : child.run v = bankPins e (Coordinates.listing e t.bag).values)
    (parentData : parent.run v = bankPins e (Coordinates.listing e P).values)
    (childFit : t.bag.card≤w) (parentFit : P.card≤w) (h : Fin w) :
    (edgeRecord h child parent).run v = recordPins e w (partialBridge e P t (h.val+1)) := by
  let src : Bank (addressWidth m) w ⊕ Bank (addressWidth m) w → Bool := Sum.elim (bankPins e (Coordinates.listing e t.bag).values) (bankPins e (Coordinates.listing e P).values)
  let E := (edgeBlock (addressWidth m) w).run src
  have B (q : Bank (addressWidth m) w) : E (.inl (h.succ,q)) =
      bankPins e (Coordinates.listing e (partialBridge e P t (h.val+1)).bag).values q := by
    rw [partial_bag]
    exact edge_bag e w t.bag P childFit parentFit h.succ q
  have N (q : Port (addressWidth m)) : E (.inr (h,q)) = pins e (diffNames e t.bag P)[h.val]? q :=
    edge_names e w t.bag P childFit parentFit (h,q)
  change (edgeFields h).run ((edgeBlock _ w).run (Sum.elim (child.run v) (parent.run v))) = _
  rw [childData,parentData]
  change (edgeFields h).run E = _
  funext p
  cases p with
  | coordinate q => exact B q
  | kind k =>
    rcases eq : (diffNames e t.bag P)[h.val]? with _|x <;> cases k <;>
      simp [edgeFields,Block.run,N,pins,eq,recordPins,partial_succ,withSlot,recordKind]
  | label j =>
    rcases eq : (diffNames e t.bag P)[h.val]? with _|x <;>
      simp [edgeFields,Block.run,N,pins,wordValue,eq,recordPins,partial_succ,withSlot,recordName,addressBits]
  | allowed r =>
    rw [partial_succ e P t h.val]
    rcases eq : (diffNames e t.bag P)[h.val]? with _|x <;>
      simp [edgeFields,Block.run,recordPins,withSlot,Binary.labelRows]

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.edgeRecord_value
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.edgeRecord_cost
