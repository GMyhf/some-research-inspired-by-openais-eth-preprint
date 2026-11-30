import Paper7.FinitePrecisionSmithDigits

/-! Put each mixed-precision digit into its own scaled additive subgroup. -/
namespace Paper7.FinitePrecision.SmithDigits

variable {p P : ℕ}

private theorem precision_split (hp : p≤P) : 2^P=2^(P-p)*2^p := by
  rw [←pow_add,Nat.sub_add_cancel hp]

def embedWord (hp : p≤P) : FinitePrecision.Word p →+ FinitePrecision.Word P where
  toFun x := ((2^(P-p)*x.val : ℕ) : FinitePrecision.Word P)
  map_zero' := by simp
  map_add' x y := by
    simp only [ZMod.val_add,←Nat.cast_add,←Nat.mul_add]
    have eq_ : (2^(P-p)*(x.val+y.val)) % (2^P)=2^(P-p)*((x.val+y.val) % (2^p)) := by
      calc
        _ = (2^(P-p)*(x.val+y.val)) % (2^(P-p)*2^p) := congrArg (fun m => (2^(P-p)*(x.val+y.val)) % m) (precision_split hp)
        _ = _ := Nat.mul_mod_mul_left _ _ _
    rw [←eq_,ZMod.natCast_mod]

theorem embed_digits (hp : p≤P) (x : FinitePrecision.Word p) :
    (embedWord hp x).val=2^(P-p)*x.val := by
  apply ZMod.val_natCast_of_lt
  calc
    _ < 2^(P-p)*2^p := Nat.mul_lt_mul_of_pos_left x.val_lt (Nat.two_pow_pos _)
    _ = 2^P := (precision_split hp).symm

theorem embed_injective (hp : p≤P) : Function.Injective (embedWord hp) := by
  intro x y h
  have digits := congrArg ZMod.val h
  simp only [embed_digits] at digits
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) digits)

def mixed {ι : Type*} {w : ι → ℕ} (bound : ∀ i, w i ≤ P) :
    ((i : ι) → FinitePrecision.Word (w i)) →+ (ι → FinitePrecision.Word P) where
  toFun x i := embedWord (bound i) (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' x y := funext fun i => map_add (embedWord (bound i)) (x i) (y i)

theorem mixed_injective {ι : Type*} {w : ι → ℕ} (bound : ∀ i, w i ≤ P) :
    Function.Injective (mixed bound) := by
  intro x y h
  exact funext fun i => embed_injective (bound i) (congrFun h i)

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.mixed_injective
