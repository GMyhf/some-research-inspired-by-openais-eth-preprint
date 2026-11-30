import CanonicalRagged
namespace SharpUpper.Canonical

def rowCharge (r : List Nat) := (r.map fun c => 4*c+8).sum

theorem row_frame_exact (r : List Nat) :
    2*(encodeList unary r).length = 2+rowCharge r := by
  induction r with
  | nil => rfl
  | cons c r ih =>
    rw [encoded_cons_length]
    have h : (unary c).length = c+1 := by simp [unary,tally]
    rw [h]
    simp only [rowCharge,List.map_cons,List.sum_cons] at *
    omega

theorem body_length_exact (rows : Rows) :
    (encodeList (encodeList unary) rows).length =
      1+4*rows.length+(rows.map rowCharge).sum := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    rw [encoded_cons_length, ih]
    have h := row_frame_exact r
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem source_length_exact (n : Nat) (rows : Rows) :
    (source n rows).length = n+2+4*rows.length+(rows.map rowCharge).sum := by
  unfold source
  rw [List.length_append, body_length_exact]
  simp [unary,tally]
  omega

theorem rowCharge_le (r : List Nat) (n : Nat) (h : ∀ c ∈ r, c < 2*n) :
    rowCharge r ≤ r.length*(8*n+4) := by
  induction r with
  | nil => simp [rowCharge]
  | cons c r ih =>
    have hc := h c (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    simp only [rowCharge,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul]
    change 4*c+8+rowCharge r ≤ _
    omega

theorem source_length_bounds (n k : Nat) (rows : Rows)
    (hw : ∀ r ∈ rows, r.length ≤ k) (hc : ∀ r ∈ rows, ∀ c ∈ r, c < 2*n) :
    n+2+4*rows.length ≤ (source n rows).length ∧
    (source n rows).length ≤ n+2+4*rows.length+k*rows.length*(8*n+4) := by
  rw [source_length_exact]
  suffices hs : (rows.map rowCharge).sum ≤ k*rows.length*(8*n+4) by omega
  induction rows with
  | nil => simp
  | cons r rows ih =>
    have ha := rowCharge_le r n (hc r (by simp))
    have hb := Nat.mul_le_mul_right (8*n+4) (hw r (by simp))
    have hrest := ih (fun x hx => hw x (by simp [hx])) (fun x hx => hc x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [show k*(rows.length+1)*(8*n+4) = k*rows.length*(8*n+4)+k*(8*n+4) by
      rw [Nat.mul_add k, Nat.mul_one, Nat.add_mul]]
    omega

#print axioms source_length_exact
#print axioms source_length_bounds
end SharpUpper.Canonical
