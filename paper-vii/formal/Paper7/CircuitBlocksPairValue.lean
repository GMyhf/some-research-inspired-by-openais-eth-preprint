import Paper7.CircuitBlocksPairs

/-! The hard physical layout computes just the second low bit of the
Hamming weight. The proof counts the actual true pair-gate records. -/

namespace Paper7.CircuitBlocks.Pairs

def ones : List Bool→ℕ
  | [] => 0
  | x::xs => x.toNat+ones xs

theorem ones_append (u v : List Bool) : ones (u++v)=ones u+ones v := by
  induction u with
  | nil => simp [ones]
  | cons a as ih => simp [ones,ih,Nat.add_assoc]

theorem parity_ones (u : List Bool) : (parity u).toNat=ones u%2 := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    change (a.xor (parity as)).toNat=(a.toNat+ones as)%2
    cases a <;> cases h : parity as <;> simp [h] at ih ⊢ <;> omega

def weight : (w : ℕ)→(Fin w→Bool)→ℕ
  | 0,_ => 0
  | w+1,x => (x 0).toNat+weight w (fun i => x i.succ)

theorem read_weight (x : Fin w→Bool) : ones ((List.finRange w).map x)=weight w x := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simpa only [List.finRange_succ,List.map_cons,List.map_map,ones,weight] using
      (congrArg (fun k => (x 0).toNat+k) (ih (x ∘ Fin.succ)))

theorem first_pairs (z : Bool) (x : Fin w→Bool) :
    ones ((List.finRange w).map (fun i => z && x i))=if z then weight w x else 0 := by
  cases z with
  | true => simpa using read_weight x
  | false =>
    induction w with
    | zero => rfl
    | succ w ih => simpa only [List.finRange_succ,List.map_cons,List.map_map,ones,Bool.false_and,
        Bool.toNat_false,Nat.zero_add,Bool.false_eq_true,if_false] using ih (x ∘ Fin.succ)

theorem true_pairs (w : ℕ) (x : Fin w→Bool) :
    ones ((list w).map (fun t => x t.1 && x t.2))=(weight w x).choose 2 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [list,List.map_append,ones_append,List.map_map,List.map_map]
    change ones ((List.finRange w).map (fun i => x 0 && x i.succ))+
      ones ((list w).map (fun t => x t.1.succ && x t.2.succ))=_
    have f := first_pairs (x 0) (fun i : Fin w => x i.succ)
    have p := ih (fun i : Fin w => x i.succ)
    rw [f,p]
    cases h : x 0 with
    | false => simp [weight,h]
    | true =>
      simp only [weight,h,Bool.toNat_true,if_true,Nat.one_add]
      rw [Nat.choose_succ_succ,Nat.choose_one_right]

theorem choose_bit (n : ℕ) : n.choose 2%2=n/2%2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    change (n+n.choose 2)%2=((n+1)/2)%2
    rw [Nat.add_mod,ih]
    have decomp := Nat.mod_add_div n 4
    have lt := Nat.mod_lt n (by decide : 0<4)
    have r : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases r with h|h|h|h <;> omega

theorem low_two (w : ℕ) (x : Fin w→Bool) :
    ((circuit w).eval x).toNat=(weight w x)/2%2 := by
  rw [circuit,aggregate_value,parity_ones,true_pairs,choose_bit]

end Paper7.CircuitBlocks.Pairs
#print axioms Paper7.CircuitBlocks.Pairs.low_two
