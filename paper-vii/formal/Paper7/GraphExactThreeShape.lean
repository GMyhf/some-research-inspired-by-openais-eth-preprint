import Paper7.GraphExactThreePrivate
import Paper7.MatchingCNF

/-! Every row has three distinct variables, every old clause emits at most
eight rows, and a private variable is only used inside its own packet. -/
namespace Paper7.GraphExactThree
open DefinitionalCNF CNFCloning
open scoped BigOperators Classical
variable {V : Type} (F : CNF V)

theorem owner_inj (s : Short F) : Function.Injective (owner F s) :=
  fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)

theorem padded_shape (s : Short F) (nd : (F[s.val].map Prod.fst).Nodup) :
    (prefix_ F s.val++filler F s).length=3 ∧ ((prefix_ F s.val++filler F s).map Prod.fst).Nodup := by
  have short:=s.2
  constructor
  · simp only [prefix_,filler,List.length_append,List.length_map,List.length_take,List.length_finRange]
    omega
  · rw [List.map_append]
    have left : (prefix_ F s.val).map Prod.fst=(F[s.val].map Prod.fst).map Sum.inl := by
      simp [prefix_,List.map_map,Function.comp_def]
    have right : (filler F s).map Prod.fst=((List.finRange 3).take (3-F[s.val].length)).map (owner F s) := by
      simp [filler,List.map_map,Function.comp_def]
    rw [left,right]
    apply (nd.map Sum.inl_injective).append ((List.nodup_finRange 3).sublist (List.take_sublist ..) |>.map (owner_inj F s))
    intro u hu hv
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hu
    obtain ⟨b,_,impossible⟩:=List.mem_map.mp hv
    contradiction

theorem block_shape (i : Fin F.length) (lim : F[i].length≤3) (nd : (F[i].map Prod.fst).Nodup) :
    (block F i).length≤8 ∧ ∀c∈block F i,c.length=3 ∧ (c.map Prod.fst).Nodup := by
  by_cases h : F[i].length<3
  · let s : Short F := ⟨i,h⟩
    rw [block,dif_pos h]
    refine ⟨by simp [rename,force_shape.1],?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hc
      obtain ⟨len,orig⟩:=force_shape.2.1 a ha
      refine ⟨(List.length_map ..).trans len,?_⟩
      simpa only [List.map_map,Function.comp_def] using orig.map (owner_inj F s)
    · exact (List.mem_singleton.mp hc) ▸ padded_shape F s nd
  · rw [block,dif_neg h]
    refine ⟨by simp,?_⟩
    intro c hc
    rw [List.mem_singleton.mp hc]
    refine ⟨(List.length_map ..).trans (by omega),?_⟩
    simpa only [prefix_,List.map_map,Function.comp_def] using nd.map (@Sum.inl_injective V (Short F×Fin 3))

theorem expanded_shape (hyp : ∀c∈F,c.length≤3 ∧ (c.map Prod.fst).Nodup) :
    (expanded F).length≤8*F.length ∧ ∀c∈expanded F,c.length=3 ∧ (c.map Prod.fst).Nodup := by
  have each (i : Fin F.length) := block_shape F i (hyp _ (List.getElem_mem ..)).1 (hyp _ (List.getElem_mem ..)).2
  constructor
  · simpa [expanded,Nat.mul_comm] using MatchingCNF.flatMap_length_bound (List.finRange F.length) (block F) 8 (fun i _ => (each i).1)
  · intro c hc
    obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hc
    exact (each i).2 c hi

theorem names_count [Fintype V] : Fintype.card (Name F)≤Fintype.card V+3*F.length := by
  have h : Fintype.card (Short F)≤F.length :=
    (Fintype.card_le_of_injective (fun i : Short F => i.val) Subtype.val_injective).trans_eq (Fintype.card_fin _)
  simp only [Name,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

end Paper7.GraphExactThree
#print axioms Paper7.GraphExactThree.expanded_shape
#print axioms Paper7.GraphExactThree.names_count
