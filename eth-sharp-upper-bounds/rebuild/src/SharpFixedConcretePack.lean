import SharpFixedConcreteMultiplicity
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Dedup

namespace SharpETH.Fixed.Concrete
local instance {n : ℕ} (F : Formula (Fin n)) : BEq (Wire F) := instBEqOfDecidableEq

open Incidence

def ownedRows (rows : List (List W)) : List (Fin rows.length × W) :=
  (List.finRange rows.length).flatMap (fun j=>(rows.get j).map (fun w=>(j,w)))

theorem owned_projection (rows : List (List W)) :
    (ownedRows rows).map Prod.snd=rows.flatten := by
  simp only [ownedRows,List.map_flatMap,List.map_map,Function.comp_def]
  have same : (fun a : Fin rows.length => List.map (fun x : W=>x) (rows.get a)) = rows.get := by
    funext a; simp
  rw [same]
  change ((List.finRange rows.length).map rows.get).flatten = rows.flatten
  rw [List.finRange_map_get]

theorem degree_filtered_focus (rows : List (List W)) (v : Fin rows.length) :
    ((ownedRows rows).filter (fun r=>decide (r.1=v))).length=(rows.get v).length := by
  let f:=fun j : Fin rows.length => (rows.get j).map (fun w=>(j,w))
  have one (j : Fin rows.length) :
      ((f j).filter (fun r=>decide (r.1=v))).length =
        if j=v then (rows.get v).length else 0 := by
    by_cases p : j=v
    · subst j; simp [f,List.filter_map,Function.comp_def]
    · simp [f,List.filter_map,Function.comp_def,p]
  have zero (xs : List (Fin rows.length)) (h : v∉xs) :
      ((xs.flatMap f).filter (fun r=>decide (r.1=v))).length=0 := by
    induction xs with
    | nil => rfl
    | cons j tl ih =>
      simp only [List.mem_cons,not_or] at h
      rw [List.flatMap_cons,List.filter_append,List.length_append,one,if_neg (Ne.symm h.1),ih h.2]
  have main (xs : List (Fin rows.length)) (nd : xs.Nodup) (has : v∈xs) :
      ((xs.flatMap f).filter (fun r=>decide (r.1=v))).length=(rows.get v).length := by
    induction xs with
    | nil => simp at has
    | cons j tl ih =>
      have h := List.nodup_cons.mp nd
      rcases List.mem_cons.mp has with rfl | has
      · rw [List.flatMap_cons,List.filter_append,List.length_append,one,if_pos rfl,zero tl h.1,Nat.add_zero]
      · have nj : j≠v := fun e=>h.1 (e.symm ▸ has)
        rw [List.flatMap_cons,List.filter_append,List.length_append,one,if_neg nj,ih h.2 has,Nat.zero_add]
  exact main (List.finRange rows.length) (List.nodup_finRange _) (List.mem_finRange v)
def numberRows (rows : List (List W)) (id : W → Fin E) : List (Occurrence rows.length E) :=
  (ownedRows rows).map (fun p=>(p.1,id p.2))

theorem number_owner_count (rows : List (List W)) (id : W → Fin E) (v : Fin rows.length) :
    ((numberRows rows id).filter (fun r=>decide (r.1=v))).length=(rows.get v).length := by
  simpa [numberRows,List.filter_map,Function.comp_def] using degree_filtered_focus rows v

theorem count_of_equiv [DecidableEq W] (l : List W) (id : W ≃ Fin E) (w : W) :
    (l.map id).count (id w)=l.count w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a=w
    · subst a; simp [ih]
    · have ne : w≠a := fun e=>h e.symm
      have h₁ : id a ≠ id w := (fun e=>h (id.injective e))
      simp [h,h₁,ih]

theorem front_count {n : ℕ} {F : Formula (Fin n)} (cs : List F)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) (id : Wire F ≃ Fin E) (w : Fin E) :
    ((numberRows (emittedRows cs) id).map Prod.snd).count w=2 := by
  rw [numberRows,List.map_map,show Prod.snd ∘ (fun p : Fin (emittedRows cs).length × Wire F=>
      (p.1,id p.2)) = id ∘ Prod.snd from rfl,← List.map_map,owned_projection]
  have hw : w=id (id.symm w) := (id.apply_symm_apply w).symm
  conv_lhs => rw [hw,count_of_equiv]
  exact emitted_exactly_two cs hd hc _

theorem packed_owner_count (xs : List (Occurrence L E)) (v : Fin L) :
    (((packed [] xs).filter (fun r=>decide (r.1=v))).map Prod.snd).length =
      (xs.filter (fun r=>decide (r.1=v))).length := by
  rw [List.length_map]
  calc
    _ = (((packed [] xs).map Prod.fst).filter (fun j=>decide (j=v))).length := by
      rw [List.filter_map,List.length_map]; rfl
    _ = (((xs.map Prod.fst)).filter (fun j=>decide (j=v))).length := by rw [keep_owners]
    _ = _ := by rw [List.filter_map,List.length_map]; rfl

theorem emitted_left_physical_degree {n : ℕ} {F : Formula (Fin n)} (cs : List F)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) (k : ℕ) (hk : ∀ C : F, C.val.card≤k)
    (id : Wire F ≃ Fin E) (v : Fin (emittedRows cs).length) (a : Fin (packed [] (numberRows (emittedRows cs) id)).length → Bool) :
    (localWord (left (numberRows (emittedRows cs) id)) v a).length ≤ max k 3 := by
  let xs:=numberRows (emittedRows cs) id
  have base : (localWord (left xs) v a).length=((emittedRows cs).get v).length := by
    unfold localWord
    rw [List.length_map,← List.length_map (f:=tagAt xs),left_filter_is_bank_slice,
      packed_owner_count,number_owner_count]
  rw [base]
  exact emitted_row_degree cs k hd hc hk _ (List.get_mem ..)

theorem right_projection (xs : List (Occurrence L E)) :
    ((packed [] xs).map Prod.snd).map Prod.fst = xs.map Prod.snd := by
  rw [keep_tags,tag_projection]

theorem right_filtered_count (xs : List (Occurrence L E)) (w : Fin E)
    (a : Fin (packed [] xs).length → Bool) :
    (localWord (right xs) w a).length=(xs.map Prod.snd).count w := by
  let ys:=packed [] xs
  have same : (fun x : Fin E => x == w) = (fun x => decide (x=w)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp
  rw [List.count_eq_countP,same,List.countP_eq_length_filter,←right_projection xs]
  unfold localWord
  rw [List.length_map]
  calc
    _ = ((((List.finRange ys.length).map ys.get).map Prod.snd).map Prod.fst |> List.filter (fun x=>decide (x=w))).length := by
      simp only [List.filter_map,List.map_map,List.length_map,Function.comp_def]
      rfl
    _ = _ := by rw [List.finRange_map_get]
theorem emitted_right_physical_degree {n : ℕ} {F : Formula (Fin n)} (cs : List F)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) (id : Wire F ≃ Fin E) (w : Fin E)
    (a : Fin (packed [] (numberRows (emittedRows cs) id)).length → Bool) :
    (localWord (right (numberRows (emittedRows cs) id)) w a).length=2 := by
  rw [right_filtered_count,front_count cs hd hc id w]
/-- Assign native old-wire IDs by the first available order of the supplied
actual occurrence bank (the concrete List.dedup order), not a chosen
Fintype equivalence. All proofs passed to the executable index are erased. -/
def inventory {n : ℕ} {F : Formula (Fin n)} (cs : List F) : List (Wire F) :=
  (emittedRows cs).flatten.dedup

theorem inventory_has {n : ℕ} {F : Formula (Fin n)} (cs : List F)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) (w : Wire F) : w∈inventory cs := by
  apply List.mem_dedup.mpr
  apply List.count_pos_iff.mp
  rw [emitted_exactly_two cs hd hc w]
  decide

def orderedId {n : ℕ} {F : Formula (Fin n)} (cs : List F)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) : Wire F ≃ Fin (inventory cs).length :=
  (List.Nodup.getEquivOfForallMemList _ (List.nodup_dedup _) (inventory_has cs hd hc)).symm

def actualRows {n : ℕ} {F : Formula (Fin n)} (cs : List F)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) :
    List (Occurrence (emittedRows cs).length (inventory cs).length) :=
  numberRows (emittedRows cs) (orderedId cs hd hc)

theorem actual_exactly_two {n : ℕ} {F : Formula (Fin n)} (cs : List F)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) (w : Fin (inventory cs).length) :
    ((actualRows cs hd hc).map Prod.snd).count w=2 :=
  front_count cs hd hc _ w
theorem actual_inventory_length {n : ℕ} {F : Formula (Fin n)} (cs : List F)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) :
    (inventory cs).length = Fintype.card (Wire F) := by
  simpa using (Fintype.card_congr (orderedId cs hd hc)).symm

theorem actual_packed_length {n : ℕ} {F : Formula (Fin n)} (cs : List F)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) :
    (packed [] (actualRows cs hd hc)).length = 2*Fintype.card (Wire F) := by
  have h:=Fintype.card_congr (physicalOrder (actualRows cs hd hc) (actual_exactly_two cs hd hc))
  simpa [Fintype.card_prod,actual_inventory_length cs hd hc,Nat.mul_comm] using h
#print axioms owned_projection
#print axioms degree_filtered_focus
#print axioms front_count
#print axioms emitted_left_physical_degree
#print axioms emitted_right_physical_degree
#print axioms inventory_has
#print axioms actual_exactly_two
#print axioms actual_inventory_length
#print axioms actual_packed_length
end SharpETH.Fixed.Concrete






