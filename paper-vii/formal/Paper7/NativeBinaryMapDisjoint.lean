import Paper7.NativeBinaryMap

/-! Copying a computed word back into its register is allowed. Source
blocks can be on either side of the destination; their actual cells
must be outside the destination interval. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat

theorem map_outside (w : ℕ) (A B : ℕ→ℕ) (d : ℕ) (f : Bool→Bool→Bool)
    (m : ℤ→Bool) (j : ℕ) (hj : j<d ∨ d+w≤j) :
    rows 0 m (mapRows w A B d f) j=m j := by
  induction w generalizing A B d m with
  | zero=>rfl
  | succ w ih=>
    change rows 0 (writeRow 0 m (gate (A 0) (B 0) d f))
      (mapRows w (fun j=>A (j+1)) (fun j=>B (j+1)) (d+1) f) j=_
    rw [ih _ _ _ _ (by omega),gate_value,if_neg (by omega)]

theorem map_disjoint (w : ℕ) (A B : ℕ→ℕ) (d : ℕ) (f : Bool→Bool→Bool)
    (m : ℤ→Bool) (ha : ∀i,i<w → A i<d ∨ d+w≤A i) (hb : ∀i,i<w → B i<d ∨ d+w≤B i) :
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
    · rw [ih _ _ _ v (by intro i hi;have:=ha (i+1) (by omega);omega)
        (by intro i hi;have:=hb (i+1) (by omega);omega)]
      apply congrArg List.ofFn
      funext i
      simp only [v,gate_value,Fin.val_succ]
      rw [if_neg (by have:=ha (i+1) (by have:=i.isLt;omega);omega),
        if_neg (by have:=hb (i+1) (by have:=i.isLt;omega);omega)]

#print axioms map_disjoint
end Paper7.NativeBinary
