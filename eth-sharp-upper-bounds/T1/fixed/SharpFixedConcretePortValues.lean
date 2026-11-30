import SharpFixedConcreteGuard

namespace SharpETH.Fixed.Concrete
open Incidence

theorem owner_slice_exact (rows : List (List W)) (v : Fin rows.length) :
    ((ownedRows rows).filter (fun r=>decide (r.1=v))).map Prod.snd=rows.get v := by
  let f:=fun j : Fin rows.length => (rows.get j).map (fun w=>(j,w))
  have one (j : Fin rows.length) :
      ((f j).filter (fun r=>decide (r.1=v))).map Prod.snd =
        if j=v then rows.get v else [] := by
    by_cases p : j=v
    · subst j; simp [f,List.filter_map,Function.comp_def]
    · simp [f,List.filter_map,Function.comp_def,p]
  have zero (xs : List (Fin rows.length)) (h : v∉xs) :
      ((xs.flatMap f).filter (fun r=>decide (r.1=v))).map Prod.snd=[] := by
    induction xs with
    | nil => rfl
    | cons j tl ih =>
      simp only [List.mem_cons,not_or] at h
      rw [List.flatMap_cons,List.filter_append,List.map_append,one,if_neg (Ne.symm h.1),ih h.2,List.nil_append]
  have main (xs : List (Fin rows.length)) (nd : xs.Nodup) (has : v∈xs) :
      ((xs.flatMap f).filter (fun r=>decide (r.1=v))).map Prod.snd=rows.get v := by
    induction xs with
    | nil => simp at has
    | cons j tl ih =>
      have h := List.nodup_cons.mp nd
      rcases List.mem_cons.mp has with rfl | has
      · rw [List.flatMap_cons,List.filter_append,List.map_append,one,if_pos rfl,zero tl h.1,List.append_nil]
      · have nj : j≠v := fun e=>h.1 (e.symm ▸ has)
        rw [List.flatMap_cons,List.filter_append,List.map_append,one,if_neg nj,ih h.2 has,List.nil_append]
  exact main (List.finRange rows.length) (List.nodup_finRange _) (List.mem_finRange v)

theorem packed_pair_projection (seen : List (Fin E)) (xs : List (Occurrence L E)) :
    (packed seen xs).map (fun p=>(p.1,p.2.1)) = xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons a tl ih => cases a; simp [packed,ih]

theorem physical_left_from_wires (rows : List (List W)) (id : W→Fin E) (v : Fin rows.length)
    (a : Fin E→Bool) :
    let xs:=numberRows rows id
    localWord (left xs) v (fun i=>a (right xs i)) = (rows.get v).map (a∘id) := by
  intro xs
  have ht : (fun i : Fin (packed [] xs).length=>a (right xs i)) = (fun i=>a ((tagAt xs i).1)) := rfl
  rw [ht]
  refine (actual_left_spins xs v (fun p=>a p.1)).trans ?_
  have hh :
      (((packed [] xs).filter (fun r=>decide (r.1=v))).map Prod.snd).map (fun p=>a p.1) =
        ((xs.filter (fun r=>decide (r.1=v))).map (fun p=>a p.2)) := by
    conv_rhs => rw [←packed_pair_projection [] xs]
    simp only [List.map_map,List.filter_map,Function.comp_def]
  rw [hh]
  unfold xs numberRows
  rw [List.filter_map,List.map_map]
  change (((ownedRows rows).filter (fun r=>decide (r.1=v))).map ((a∘id) ∘ Prod.snd)) = _
  rw [←List.map_map,owner_slice_exact]

theorem neutral_old_word (f : Fin E → Fin V) (n : ℕ)
    (v : Fin V) (a : Fin (E+n)→Bool) :
    localWord (appendNeutral f n) (Fin.castAdd n v) a =
      localWord f v (fun i=>a (Fin.castAdd n i)) := by
  unfold localWord
  rw [finrange_append,List.filter_append,List.filter_map,List.filter_map,
    List.map_append,List.map_map,List.map_map]
  have ff (e : Fin E) : decide (appendNeutral f n (Fin.castAdd n e)=Fin.castAdd n v) =
      decide (f e=v) := by simp [appendNeutral]
  have no (e : Fin n) : decide (appendNeutral f n (Fin.natAdd E e)=Fin.castAdd n v) = false := by
    simp only [appendNeutral,Fin.addCases_right]
    apply decide_eq_false
    intro h
    have := v.isLt
    have ev := congrArg (fun j : Fin (V+n)=>j.val) h
    simp at ev
    omega
  simp [Function.comp_def,ff,no]

theorem neutral_new_word (f : Fin E → Fin V) (n : ℕ)
    (v : Fin n) (a : Fin (E+n)→Bool) :
    localWord (appendNeutral f n) (Fin.natAdd V v) a = [a (Fin.natAdd E v)] := by
  let out := localWord (appendNeutral f n) (Fin.natAdd V v) a
  have size : out.length=1 := neutral_has_unary_arity f n v a
  have mem : a (Fin.natAdd E v) ∈ out :=
    (callback_mem ..).mpr ⟨Fin.natAdd E v,by simp [appendNeutral],rfl⟩
  cases h : out with
  | nil => rw [h] at mem; simp at mem
  | cons q tl =>
    rw [h,List.length_cons] at size
    have e : tl=[] := List.length_eq_zero_iff.mp (by omega)
    subst tl
    rw [h] at mem
    simp only [List.mem_singleton] at mem
    change out=[a (Fin.natAdd E v)]
    rw [h,mem]
#print axioms owner_slice_exact
#print axioms packed_pair_projection
#print axioms physical_left_from_wires
#print axioms neutral_old_word
#print axioms neutral_new_word
end SharpETH.Fixed.Concrete




