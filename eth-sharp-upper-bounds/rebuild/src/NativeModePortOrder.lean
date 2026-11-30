import NativeModeSelector
import NativePortFilter

set_option autoImplicit false
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Menu (Base Slot indices wirePairs left right sAt Wires)
open RawMenu (Job)
open NativeDescriptorMonomials (segment)
open SharpETH.Compact (portIds pairIds)

def endpoint {a : Base} (side : Bool) (q : Slot a) : Fin a.J :=
  if side then q.2 else q.1

def groupIndices (a : Base) (side : Bool) (g : Fin a.J) :=
  (indices a).filter (fun q=>decide (endpoint side q=g))

def groupMode (a : Base) (d : Slot a→Nat) (side : Bool) (g : Fin a.J) :
    RawMenu.Job (widthPlan side) :=
  ⟨a,(groupIndices a side g).map (fun q=>⟨q.1.val,q.2.val,d q⟩)⟩

theorem repeat_filter {A : Type} (xs : List A) (p : A→Bool) (n : A→Nat) :
    (xs.flatMap (fun x=>List.replicate (n x) x)).filter p =
      (xs.filter p).flatMap (fun x=>List.replicate (n x) x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.filter_append,ih,List.filter_replicate]
    cases hp:p x <;> simp [hp]

theorem selector_physical (a : Base) (d : Slot a→Nat) (side : Bool)
    (g h : Fin a.J) :
    (widths a side (groupMode a d side g).requests).flatMap (segment h.val) =
      (portIds (fun e : Wires a d=> endpoint side ((wirePairs a d).get e)) g).map
        (fun e=>decide (endpoint (!side) ((wirePairs a d).get e)=h)) := by
  let p := fun q : Slot a => decide (endpoint side q=g)
  let f := fun q : Slot a => decide (endpoint (!side) q=h)
  unfold portIds
  change _=(((List.finRange (wirePairs a d).length).filter (p ∘ (wirePairs a d).get)).map
    (f ∘ (wirePairs a d).get))
  rw [← List.map_map,← List.filter_map,List.finRange_map_get]
  unfold wirePairs
  rw [repeat_filter, List.map_flatMap]
  unfold widths groupMode groupIndices
  simp only [List.map_map,List.flatMap_map,List.map_replicate]
  apply List.flatMap_congr
  intro x _
  cases side <;> simp [NativeDescriptorMonomials.segment,opposite,endpoint,f,sAt,Menu.selection,Fin.ext_iff]

theorem filter_selected_owned {A : Type} [DecidableEq A] (xs : List A) (x : A)
    (nd : xs.Nodup) (h : x∈xs) : xs.filter (fun y=>decide (y=x))=[x] := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    by_cases e : a=x
    · subst a
      have ht : ¬ x∈as := (List.nodup_cons.mp nd).1
      have z : as.filter (fun y=>decide (y=x))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        intro q
        exact ht (q ▸ hy)
      simp [z]
    · have m : x∈as := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      simp [e,ih nd.of_cons m]

/-- The port word selected by this compact block has the chosen binomial
width, including width zero. This follows from the same generated graph
list, not from an independent enumeration on either side. -/
theorem pair_count_physical (a : Base) (d : Slot a→Nat) (q : Slot a) :
    (pairIds (left a d) (right a d) q.1 q.2).length=(sAt a d q).width := by
  let p := fun x : Slot a=>decide (x.1=q.1) && decide (x.2=q.2)
  unfold pairIds
  change ((List.finRange (wirePairs a d).length).filter (p ∘ (wirePairs a d).get)).length=_
  rw [← List.length_map (f:=(wirePairs a d).get),← List.filter_map,List.finRange_map_get]
  unfold wirePairs
  rw [repeat_filter]
  have only : (indices a).filter p=[q] := by
    have hq : q∈indices a := by
      exact List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
    have nd : (indices a).Nodup := by
      unfold indices
      exact List.Nodup.product (List.nodup_finRange _) (List.nodup_finRange _)
    have eq : ∀ x : Slot a,p x=true ↔ x=q := by
      intro x
      simp [p,Prod.ext_iff]
    have cp : p=(fun y=>decide (y=q)) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact eq x
    rw [cp]
    exact filter_selected_owned _ q nd hq

  simp [only]
private theorem product_cons_raw {A B : Type} (a : A) (xs : List A) (ys : List B) :
    (a::xs).product ys = ys.map (fun y=>(a,y))++xs.product ys := rfl

theorem filter_product_left {A B : Type} [DecidableEq A]
    (xs : List A) (ys : List B) (v : A) :
    (xs.product ys).filter (fun q=>decide (q.1=v)) =
      (xs.filter (fun q=>decide (q=v))).product ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [product_cons_raw,List.filter_append,ih,List.filter_map]
    by_cases hx:x=v <;> simp [hx,Function.comp_def,product_cons_raw]

theorem filter_product_right {A B : Type} [DecidableEq B]
    (xs : List A) (ys : List B) (v : B) :
    (xs.product ys).filter (fun q=>decide (q.2=v)) =
      xs.product (ys.filter (fun q=>decide (q=v))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [product_cons_raw,product_cons_raw,List.filter_append,ih,List.filter_map]
    rfl

theorem product_singleton_right_map {A B : Type} (xs : List A) (v : B) :
    xs.product [v]=xs.map (fun x=>(x,v)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [product_cons_raw,ih]

theorem group_indices_order (a : Base) (side : Bool) (g : Fin a.J) :
    groupIndices a side g=(List.finRange a.J).map (fun h=>if side then (h,g) else (g,h)) := by
  have f := filter_selected_owned (List.finRange a.J) g (List.nodup_finRange _) (List.mem_finRange _)
  cases side with
  | false =>
    unfold groupIndices indices
    change ((List.finRange a.J).product (List.finRange a.J)).filter (fun q=>decide (q.1=g))=_
    rw [filter_product_left,f]
    change (List.finRange a.J).map (fun h=>(g,h))++[]=_
    simp
  | true =>
    unfold groupIndices indices
    change ((List.finRange a.J).product (List.finRange a.J)).filter (fun q=>decide (q.2=g))=_
    rw [filter_product_right,f,product_singleton_right_map]
    rfl

#print axioms group_indices_order
#print axioms selector_physical
#print axioms pair_count_physical
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata







