import Paper7.NativeBinaryRipple

/-! Actual parallel bit operations compiled as addressed serial rows.
The read addresses are arbitrary public maps into the retained prefix. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat

def mapRows : ℕ→(ℕ→ℕ)→(ℕ→ℕ)→ℕ→(Bool→Bool→Bool)→List Row
  | 0,_,_,_,_=>[]
  | w+1,A,B,d,f=>gate (A 0) (B 0) d f::mapRows w (fun j=>A (j+1)) (fun j=>B (j+1)) (d+1) f

theorem map_length (w : ℕ) (A B : ℕ→ℕ) (d : ℕ) (f : Bool→Bool→Bool) :
    (mapRows w A B d f).length=w := by
  induction w generalizing A B d with
  | zero=>rfl
  | succ w ih=>simp only [mapRows,List.length_cons,ih]

theorem map_old (w : ℕ) (A B : ℕ→ℕ) (d : ℕ) (f : Bool→Bool→Bool)
    (m : ℤ→Bool) (j : ℕ) (hj : j<d) : rows 0 m (mapRows w A B d f) j=m j := by
  induction w generalizing A B d m with
  | zero=>rfl
  | succ w ih=>
    change rows 0 (writeRow 0 m (gate (A 0) (B 0) d f))
      (mapRows w (fun j=>A (j+1)) (fun j=>B (j+1)) (d+1) f) j=_
    rw [ih _ _ _ _ (by omega),gate_value,if_neg (by omega)]

theorem map_value (w : ℕ) (A B : ℕ→ℕ) (d : ℕ) (f : Bool→Bool→Bool)
    (m : ℤ→Bool) (ha : ∀i,i<w → A i<d) (hb : ∀i,i<w → B i<d) :
    view (rows 0 m (mapRows w A B d f)) d w=
      List.ofFn (fun i : Fin w=>f (m (A i)) (m (B i))) := by
  induction w generalizing A B d m with
  | zero=>simp [view]
  | succ w ih=>
    let v:=writeRow 0 m (gate (A 0) (B 0) d f)
    change view (rows 0 v (mapRows w (fun j=>A (j+1)) (fun j=>B (j+1)) (d+1) f)) d (w+1)=_
    rw [view,List.ofFn_succ]
    congr 1
    · rw [map_old w _ _ (d+1) f v d (by omega)]
      simp [v,gate_value]
    · rw [ih _ _ _ v (fun i hi=>(ha (i+1) (by omega)).trans_le (Nat.le_succ _))
        (fun i hi=>(hb (i+1) (by omega)).trans_le (Nat.le_succ _))]
      apply congrArg List.ofFn
      funext i
      simp only [v,gate_value,Fin.val_succ]
      rw [if_neg (by have:=ha (i+1) (by have:=i.isLt;omega);omega),
        if_neg (by have:=hb (i+1) (by have:=i.isLt;omega);omega)]

theorem map_inside (w : ℕ) (A B : ℕ→ℕ) (d : ℕ) (f : Bool→Bool→Bool)
    (ha : ∀i,i<w → A i<d) (hb : ∀i,i<w → B i<d) : Inside (d+w) (mapRows w A B d f) := by
  induction w generalizing A B d with
  | zero=>intro r hr;simp [mapRows] at hr
  | succ w ih=>
    intro r hr
    rcases List.mem_cons.mp hr with rfl|later
    · have:=ha 0 (by omega);have:=hb 0 (by omega);dsimp [gate];omega
    · have h:=ih (fun j=>A (j+1)) (fun j=>B (j+1)) (d+1)
        (fun i hi=>(ha (i+1) (by omega)).trans_le (Nat.le_succ _))
        (fun i hi=>(hb (i+1) (by omega)).trans_le (Nat.le_succ _)) r later
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

#print axioms map_value
end Paper7.NativeBinary
