import ClauseTalliedIndex

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
private theorem plen (a b : List Bool) : (pair a b).length=2*a.length+1+b.length :=
  SharpUpper.Canonical.pair_length _ _

def serialInput {α : Type} (enc : α → List Bool) (xs : List α) :=
  rowBank (xs.map enc)

theorem prefix_flatMap (emit : α → List Bool) (xs : List α) (i : Nat) :
    (xs.take (i+1)).flatMap emit =
    (xs.take i).flatMap emit ++ ((xs.drop i).take 1).flatMap emit := by
  rw [List.take_add,List.flatMap_append]

theorem payload_le_bank (enc : α → List Bool) (xs : List α) (x : α) (h : x ∈ xs) :
    (enc x).length ≤ (serialInput enc xs).length := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [serialInput,List.map_cons,rowBank_cons,plen] at ⊢
    rcases List.mem_cons.mp h with e | m
    · rw [e]; omega
    · have h0 := ih m
      unfold serialInput at h0
      omega

theorem frameSuffix_le (enc : α → List Bool) (xs : List α) (i : Nat) :
    (serialInput enc (xs.drop i)).length ≤ (serialInput enc xs).length := by
  unfold serialInput
  rw [List.map_drop]
  exact rowBank_drop _ _

theorem flatMagnitude (emit : α → List Bool) (xs : List α) (B : Nat)
    (bound : ∀ b ∈ xs, (emit b).length ≤ B) :
    (xs.flatMap emit).length ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have a := bound x (by simp)
    have c := ih (fun b bh => bound b (List.mem_cons_of_mem _ bh))
    omega

#print axioms prefix_flatMap
#print axioms payload_le_bank
#print axioms frameSuffix_le
#print axioms flatMagnitude
end SharpETH.GeneralSender.ClauseBank
