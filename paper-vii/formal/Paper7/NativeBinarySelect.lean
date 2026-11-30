import Paper7.NativeBinaryBitwise

/-! An actual polynomial-size row program selects one whole register
using the one-hot predecessor field from a public arithmetic file. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat

def selectedAt (d w k : ℕ) := d+2*w*k

def selectRows (w : ℕ) : ℕ→(ℕ→ℕ)→ℕ→ℕ→List Row
  | 0,_,_,d=>zeroRows w d
  | k+1,A,flags,d=>
    selectRows w k A flags d++
    maskRows w (A k) (flags+k) (selectedAt d w k+w)++
    joinRows w (selectedAt d w k) (selectedAt d w k+w) (selectedAt d w (k+1))

theorem select_old (w k : ℕ) (A : ℕ→ℕ) (flags d : ℕ) (m : ℤ→Bool) (j : ℕ) (hj : j<d) :
    rows 0 m (selectRows w k A flags d) j=m j := by
  induction k with
  | zero=>exact map_old w _ _ d _ m j hj
  | succ k ih=>
    rw [selectRows,rows_append,rows_append,joinRows,map_old w _ _ _ _ _ j (by dsimp [selectedAt];nlinarith),
      maskRows,map_old w _ _ _ _ _ j (by dsimp [selectedAt];nlinarith)]
    exact ih

theorem select_value (w k : ℕ) (A : ℕ→ℕ) (flags d pick x : ℕ) (m : ℤ→Bool)
    (hb : ∀i,i<k → A i+w≤d) (hf : flags+k≤d)
    (field : ∀i,i<k → m (flags+i:ℕ)=decide (i=pick))
    (word : view m (A pick) w=BitStream.low w x []) :
    view (rows 0 m (selectRows w k A flags d)) (selectedAt d w k) w=
      BitStream.low w (if pick<k then x else 0) [] := by
  induction k with
  | zero=>simpa [selectRows,selectedAt] using zero_value w d m
  | succ k ih=>
    let p:=selectedAt d w k
    let m1:=rows 0 m (selectRows w k A flags d)
    let m2:=rows 0 m1 (maskRows w (A k) (flags+k) (p+w))
    have first_ : view m1 p w=BitStream.low w (if pick<k then x else 0) []:=
      ih (fun i hi=>hb i (by omega)) (by omega) (fun i hi=>field i (by omega))
    have current : A k+w≤d:=hb k (by omega)
    have old1 (j : ℕ) (hj : j<d) : m1 j=m j:=select_old w k A flags d m j hj
    have flag : m1 (flags+k:ℕ)=decide (k=pick):=(old1 _ (by omega)).trans (field k (by omega))
    have keep : view m2 p w=BitStream.low w (if pick<k then x else 0) []:=
      (below_view m1 m2 (p+w) p w (fun j hj=>map_old w _ _ _ _ m1 j hj) le_rfl).trans first_
    have mask_ : view m2 (p+w) w=BitStream.low w (if k=pick then x else 0) []:=by
      by_cases eq : k=pick
      · have source : view m1 (A k) w=BitStream.low w x []:=by
          apply (below_view m m1 d (A k) w old1 current).trans
          simpa only [eq] using word
        have bit : m1 (flags+k:ℕ)=true:=by simp only [flag,decide_eq_true eq]
        rw [if_pos eq]
        exact (mask_copy w _ _ _ m1 (by dsimp [p,selectedAt];nlinarith) (by dsimp [p,selectedAt];nlinarith) bit).trans source
      · have bit : m1 (flags+k:ℕ)=false:=by simp only [flag,decide_eq_false eq]
        rw [if_neg eq]
        exact mask_zero w _ _ _ m1 (by dsimp [p,selectedAt];nlinarith) (by dsimp [p,selectedAt];nlinarith) bit
    have joined:=join_value w p (p+w) (selectedAt d w (k+1))
      (if pick<k then x else 0) (if k=pick then x else 0) m2
      (by dsimp [p,selectedAt];nlinarith) (by dsimp [p,selectedAt];nlinarith) keep mask_
    have number : ((if pick<k then x else 0) ||| (if k=pick then x else 0))=
        (if pick<k+1 then x else 0):=by
      by_cases less : pick<k
      · have ne : k≠pick:=by omega
        simp [less,ne,show pick<k+1 by omega]
      · by_cases eq : k=pick
        · simp [eq]
        · simp [less,eq,show ¬pick<k+1 by omega]
    rw [number] at joined
    simpa only [selectRows,rows_append,m1,m2,p] using joined

#print axioms select_value
end Paper7.NativeBinary
