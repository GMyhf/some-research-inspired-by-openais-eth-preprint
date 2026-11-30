import Paper7.DNNFOriginalPublicGateBus

/-! The measured bag ordinal covers every position of the original
file's bag list. The selected variable names at each position are the
variables of the original typed site. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource BitRows BitStream DefinitionalCNF WordSimulation
open SourceTape SourceTape.BagSource Origins

def bagsInOrder : Shape V→List (List V) | .bag b=>[b] | .attach l r=>bagsInOrder l++bagsInOrder r
theorem bag_order (s : Shape V):(paths s).map (fun p=>(bagAt s p).getD [])=bagsInOrder s:=by
  induction s with
  | bag=>rfl
  | attach l r il ir=>
    simp only [paths,List.map_append,List.map_map,bagsInOrder]
    exact congrArg₂ List.append il ir

theorem order_count (s : Shape V):(bagsInOrder s).length=leaves s:=by induction s <;> simp_all [bagsInOrder,leaves]

theorem moved_site (s : Shape V) (o : ℕ) (i : Site s):ordinal s o i=o+ordinal s 0 i:=by
  induction s generalizing o with
  | bag=>simp [ordinal]
  | attach l r il ir=>
    cases i with
    | inl a=>exact il _ _
    | inr a=>change ordinal r (o+leaves l) a=o+ordinal r (0+leaves l) a
             rw [ir _ _,ir (0+leaves l) a,Nat.zero_add,Nat.add_assoc]

theorem site_entry (s : Shape V) (i : Site s):(bagsInOrder s)[ordinal s 0 i]?=some (bagWords s i):=by
  induction s with
  | bag=>rfl
  | attach l r il ir=>
    cases i with
    | inl a=>
      have ih:=il a
      exact (List.getElem?_append_left (l₂:=bagsInOrder r) (List.getElem?_eq_some_iff.mp ih).choose).trans ih
    | inr a=>
      change (bagsInOrder l++bagsInOrder r)[ordinal r (0+leaves l) a]?=some (bagWords r a)
      rw [moved_site r (0+leaves l) a,Nat.zero_add,←order_count l,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
      exact ir a

def siteIndex (s : Shape V) (i : Site s):Fin (paths s).length:=
  ⟨ordinal s 0 i,((List.getElem?_eq_some_iff.mp (site_entry s i)).choose).trans_eq ((order_count s).trans (bags_are_leaves s))⟩

theorem all_sites (s : Shape V) (k : ℕ) (low:k<leaves s):∃i : Site s,ordinal s 0 i=k:=by
  induction s generalizing k with
  | bag b=>exact ⟨(),(Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ low)).symm⟩
  | attach l r il ir=>
    change k<leaves l+leaves r at low
    by_cases h:k<leaves l
    · obtain ⟨i,eq⟩:=il k h;exact ⟨.inl i,eq⟩
    · obtain ⟨i,eq⟩:=ir (k-leaves l) (by omega)
      refine ⟨.inr i,?_⟩
      change ordinal r (0+leaves l) i=k
      rw [moved_site,eq];omega

theorem index_onto (s : Shape V):Function.Surjective (siteIndex s):=by
  intro k;obtain ⟨i,h⟩:=all_sites s k.val (k.isLt.trans_eq (bags_are_leaves s).symm)
  exact ⟨i,Fin.ext h⟩

theorem site_words (s : Shape V) (i : Site s):originalBag s (ordinal s 0 i)=bagWords s i:=by
  let k:=siteIndex s i
  have entry:=site_entry s i
  rw [←bag_order] at entry
  have lo:ordinal s 0 i<(paths s).length:=k.isLt
  rw [List.getElem?_map,List.getElem?_eq_getElem lo,Option.map_some,Option.some.injEq] at entry
  rw [←entry]
  change (((paths s)[k.val]?).bind (bagAt s)).getD []=((bagAt s ((paths s)[k.val])).getD [])
  rw [List.getElem?_eq_getElem k.isLt];rfl

theorem selected_vars (s : Shape (Fin m)) (i : Site s):chosenSet s (some (ordinal s 0 i))=(bagWords s i).toFinset:=by
  have h:ordinal s 0 i<(paths s).length:=(siteIndex s i).isLt
  simp only [chosenSet,Option.elim_some,if_pos h,site_words]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.selected_vars
