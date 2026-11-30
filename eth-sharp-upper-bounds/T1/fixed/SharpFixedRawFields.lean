import SharpFixedIncidenceBank

namespace SharpETH.Fixed.Incidence

/-- The literal CP74 fixed-width big-endian algorithm. For legal IDs the
leading comparison is the most significant bit. Out-of-range IDs are
not needed, but the definition even matches the original there. -/
def nativeDigits : (w : ℕ) → ℕ → Fin w → Bool
  | 0,_ => Fin.elim0
  | w+1,m => Fin.cases (decide (2^w ≤ m)) (nativeDigits w (m % 2^w))

def nativeField (w id : ℕ) : List Bool := List.ofFn (nativeDigits w id)
def rawRow (lw rw : ℕ) (x y : ℕ) (Y X : Bool) : List Bool :=
  nativeField lw x ++ (nativeField rw y ++ [Y,X])

def rawFields (x : Fin E → Fin L) (y : Fin E → Fin R) (Y X : Fin E → Bool) : List Bool :=
  (List.finRange E).flatMap (fun i=>rawRow L.size R.size (x i).val (y i).val (Y i) (X i))

theorem raw_row_length (lw rw x y : ℕ) (Y X : Bool) :
    (rawRow lw rw x y Y X).length=lw+rw+2 := by
  simp [rawRow,nativeField,Nat.add_assoc]

theorem flat_fixed_len (rows : List A) (encode : A → List Bool) (width : ℕ)
    (h : ∀ a, (encode a).length=width) :
    (rows.flatMap encode).length=rows.length*width := by
  induction rows with
  | nil => simp
  | cons a tl ih => simp [ih,h,Nat.add_mul,Nat.add_comm]

theorem raw_fields_length (x : Fin E → Fin L) (y : Fin E → Fin R) (Y X : Fin E → Bool) :
    (rawFields x y Y X).length = E * (L.size + R.size + 2) := by
  unfold rawFields
  rw [flat_fixed_len _ _ _ (fun _=>raw_row_length ..),List.length_finRange]

#print axioms raw_row_length
#print axioms raw_fields_length
end SharpETH.Fixed.Incidence
