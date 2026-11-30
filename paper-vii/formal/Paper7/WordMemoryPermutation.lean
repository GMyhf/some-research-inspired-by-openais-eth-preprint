import Paper7.WordMemoryBitonic

/-! Every piece of Batcher wiring preserves all payload multiplicities. In
particular the sorted active log contains exactly its original records. -/
namespace Paper7.WordSimulation.Bitonic

def values (n : ℕ) (f : ℕ → α) := (List.range n).map f

theorem values_ext (n : ℕ) (f g : ℕ → α) (eq : ∀ i<n, f i = g i) :
    values n f = values n g := List.map_congr_left fun _ hi => eq _ (List.mem_range.mp hi)

theorem values_add (a b : ℕ) (f : ℕ → α) :
    values (a+b) f = values a f ++ values b (fun i => f (i+a)) := by
  simp [values,List.range_add,List.map_map,Nat.add_comm,Function.comp_def]

theorem values_join (h : ℕ) (f g : ℕ → α) :
    values (h+h) (joinAt h f g) = values h f ++ values h g := by
  rw [values_add]
  congr 1
  · exact values_ext _ _ _ (fun i hi => if_pos hi)
  · exact values_ext _ _ _ (fun i _ => by simp [joinAt])

theorem values_succ (n : ℕ) (f : ℕ → α) :
    values (n+1) f = f 0 :: values n (fun i => f (i+1)) := by
  simp [values,List.range_succ_eq_map,List.map_map,Function.comp_def]

theorem values_reverse (n : ℕ) (f : ℕ → α) :
    values n (fun i => f (n-1-i)) = (values n f).reverse := by
  unfold values
  rw [←List.map_reverse,List.range_eq_range',List.reverse_range']
  simp [List.map_map,Function.comp_def,List.range_eq_range']

theorem cross_perm {α : Type} [LinearOrder α] (n : ℕ) (a b : ℕ → α) :
    (values n a ++ values n b).Perm
      (values n (fun i => min (a i) (b i)) ++ values n (fun i => max (a i) (b i))) := by
  induction n generalizing a b with
  | zero => simp [values]
  | succ n ih =>
    have tailPerm := ih (fun i => a (i+1)) (fun i => b (i+1))
    rw [List.perm_iff_count] at tailPerm ⊢
    intro z
    specialize tailPerm z
    simp only [List.count_append] at tailPerm
    simp only [values_succ,List.count_append,List.count_cons]
    by_cases h : a 0 ≤ b 0
    · rw [min_eq_left h,max_eq_right h]
      omega
    · have h' := le_of_not_ge h
      rw [min_eq_right h',max_eq_left h']
      omega

theorem Net.permutation {α : Type} [LinearOrder α] {k : ℕ} (c : Net k) (x : ℕ → α) :
    (values (slots k) x).Perm (values (slots k) (c.run x)) := by
  induction c generalizing x with
  | id => exact List.Perm.refl _
  | seq a b ha hb => exact (ha x).trans (hb (a.run x))
  | half a b ha hb =>
    simp only [slots,Net.run,values_join]
    rw [values_add]
    exact (ha x).append (hb _)
  | cross k =>
    simp only [slots,Net.run,values_join]
    rw [values_add]
    exact cross_perm _ _ _
  | reverseRight k =>
    simp only [slots,Net.run,values_join]
    rw [values_add,values_reverse (slots k) (fun i => x (i+slots k))]
    exact (List.Perm.refl _).append (List.reverse_perm _).symm

theorem sort_pairwise {α : Type} [LinearOrder α] (k : ℕ) (x : ℕ → α) :
    (values (slots k) ((sort k).run x)).Pairwise (· ≤ ·) := by
  apply List.pairwise_map.mpr
  exact List.pairwise_lt_range.imp_of_mem (fun _ hj hij => sort_order k x (Nat.le_of_lt hij) (List.mem_range.mp hj))

end Paper7.WordSimulation.Bitonic
#print axioms Paper7.WordSimulation.Bitonic.Net.permutation
