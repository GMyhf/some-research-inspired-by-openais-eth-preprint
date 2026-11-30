import Paper7.NativeModeOriginalBudget

/-! Finite ordered search over the printed mode weights, with both
the remaining weighted budget and the remaining total degree live.
An infeasible prefix is discarded before any extension is visited. -/
namespace Paper7.NativeDfsBudget
open scoped BigOperators

def cost : List ℕ→List ℕ→ℕ
  | w::ws,x::xs=>w*x+cost ws xs
  | _,_=>0

def entries : List ℕ→ℕ→ℕ→List (List ℕ)
  | [],_,_=>[[]]
  | w::ws,p,m=>(List.range (m+1)).flatMap (fun x=>
      if w*x≤p then (entries ws (p-w*x) (m-x)).map (x::·) else [])

theorem membership (ws xs:List ℕ) (p m:ℕ):
    xs∈entries ws p m ↔ xs.length=ws.length ∧ xs.sum≤m ∧ cost ws xs≤p:=by
  induction ws generalizing xs p m with
  | nil=>cases xs <;>simp [entries,cost]
  | cons w ws ih=>
    cases xs with
    | nil=>
      simp only [entries,List.mem_flatMap,List.mem_range,List.length_nil,List.length_cons,Nat.zero_ne_add_one,false_and,iff_false]
      rintro ⟨j,_,hj⟩
      by_cases fits:w*j≤p <;>simp [fits] at hj
    | cons x xs=>
      simp only [entries,List.mem_flatMap,List.mem_range,List.length_cons,Nat.add_left_inj,List.sum_cons,cost]
      constructor
      · rintro ⟨j,hj,yes⟩
        split at yes
        next fit=>
          obtain ⟨zs,inside,equal⟩:=List.mem_map.mp yes
          cases equal
          obtain ⟨len,num,wt⟩:=(ih _ _ _).mp inside
          exact ⟨len,by omega,by omega⟩
        next=>simp at yes
      · rintro ⟨len,size_,wt⟩
        refine ⟨x,by omega,?_⟩
        have fit:w*x≤p:=by omega
        rw [if_pos fit]
        exact List.mem_map.mpr ⟨xs,(ih _ _ _).mpr ⟨len,by omega,by omega⟩,rfl⟩

theorem no_repeats (ws:List ℕ) (p m:ℕ):(entries ws p m).Nodup:=by
  induction ws generalizing p m with
  | nil=>simp [entries]
  | cons w ws ih=>
    unfold entries
    apply List.nodup_flatMap.mpr;constructor
    · intro x _;split
      · exact (ih _ _).map (fun _ _ eq_=>List.cons.inj eq_ |>.2)
      · exact List.nodup_nil
    · apply List.Pairwise.imp _ List.nodup_range
      intro i j ne
      apply List.disjoint_left.mpr
      intro z left right
      dsimp only at left right
      split at left
      next=>split at right
            next=>obtain ⟨x,_,rfl⟩:=List.mem_map.mp left
                  obtain ⟨y,_,eq_⟩:=List.mem_map.mp right
                  exact ne (List.cons.inj eq_).1.symm
            next=>simp at right
      next=>simp at left

theorem zero_possible (ws:List ℕ) (p m:ℕ):(entries ws p m).length≥1:=by
  have zero (ls:List ℕ):cost ls (List.replicate ls.length 0)=0:=by
    induction ls with
    | nil=>rfl
    | cons j js ih=>simp only [List.length_cons,List.replicate_succ,cost,Nat.mul_zero,Nat.zero_add,ih]
  have empty_:List.replicate ws.length 0∈entries ws p m:=(membership ..).mpr (by simp [zero])
  exact List.length_pos_of_mem empty_

end Paper7.NativeDfsBudget
#print axioms Paper7.NativeDfsBudget.membership
#print axioms Paper7.NativeDfsBudget.no_repeats
