import Paper7.BackdoorPhysicalCountRound
import Paper7.NativeDfsStateOriginal

namespace Paper7.QuadraticVerifier.BackdoorCount.Branches
open NativeDfsControl NativeDfsControl.Exchange CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

def overhead (L W:ℕ):ℕ:=128*(L+W+2)
theorem overheads (xs ys:List Bool) (L W t m:ℕ) (hx:xs.length≤L) (hy:ys.length≤L) (live:0<m) (le_:t≤m*W):
    Controller.fee xs ys t≤m*overhead L W ∧ Controller.room xs ys W≤overhead L W:=by
  let w:=Exchange.width (Controller.source false xs) (Controller.source false ys)
  have wx:w≤2*(L+1)+1:=by
    change max (Controller.source false xs).length (Controller.source false ys).length≤_
    rw [Controller.source_length,Controller.source_length];omega
  have exchange:Exchange.sweepTime (Controller.source false xs) (Controller.source false ys)=1+w+1+w+1:=rfl
  have increase:=Nat.le_mul_of_pos_left (128*(L+2)) live
  have time:128*t≤128*(m*W):=Nat.mul_le_mul_left 128 le_
  have scaled:128*(m*W)=m*(128*W):=by ac_rfl
  rw [scaled] at time
  have total:m*overhead L W=m*(128*(L+2))+m*(128*W):=by unfold overhead;ring
  rw [total];constructor
  · change 28*((xs.length+1)+(ys.length+1)+t+1)+2+Exchange.sweepTime _ _+2≤_;rw [exchange];omega
  · change max (16*((xs.length+1)+(ys.length+1)+W+1)) (Exchange.sweepTime _ _+2)≤128*(L+W+2);rw [exchange];omega

theorem fold_bound (xs:List ℕ) (c h:ℕ) (hc:c≤h) (ok:∀x∈xs,x≤h):xs.foldl max c≤h:=by
  induction xs generalizing c with
  | nil=>exact hc
  | cons x xs ih=>exact ih (max c x) (max_le hc (ok x (List.mem_cons_self ..))) (fun y hy=>ok y (List.mem_cons_of_mem _ hy))

theorem aggregate (states:ℕ→List Bool) (T scale:ℕ→ℕ) (H L W:ℕ) (length_:∀i, (states i).length≤L)
    (positive:∀i<H,0<scale i) (time:∀i<H,T i≤scale i*W):
    Controller.spent states T H≤(∑i∈Finset.range H,scale i)*overhead L W ∧
      Controller.spaceAt states (fun _=>W) H≤overhead L W:=by
  have one (j:ℕ) (hj:j<H):=overheads (states j) (states (j+1)) L W (T j) (scale j) (length_ j) (length_ _) (positive j hj) (time j hj)
  constructor
  · have run (h:ℕ) (cap:h≤H):Controller.spent states T h≤(∑j∈Finset.range h,scale j)*overhead L W:=by
      induction h with
      | zero=>simp [Controller.spent]
      | succ h ih=>
        have earlier:=ih (by omega);have next_:=(one h (by omega)).1
        have add:Controller.spent states T (h+1)=Controller.spent states T h+Controller.fee (states h) (states (h+1)) (T h):=by
          simp only [Controller.spent,List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
        rw [add,Finset.sum_range_succ,Nat.add_mul];omega
    exact run H le_rfl
  · apply fold_bound _ 0 _ (Nat.zero_le _);intro x hit
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hit
    exact (one i (List.mem_range.mp hi)).2

end Paper7.QuadraticVerifier.BackdoorCount.Branches
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Branches.aggregate

