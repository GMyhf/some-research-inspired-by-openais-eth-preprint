import Paper7.FinitePrecisionPublicPathsWidths
import Paper7.FinitePrecisionErrorRules

/-! The path precision is sufficient along the actual selected integral
trace over any discretely valued field with an explicitly normalized
public uniformizer. Gate rounding and external digits are assumed only
at records from which the output can be reached. -/

namespace Paper7.NumericalPrecision.PublicPaths
open SharedCircuit BinaryTrace WordSimulation
variable {I K : Type} [Field K] {n : ℕ}

theorem public_power (v : Val (K:=K)) (pi : K) (norm : v pi=(1:ℤ)) (s : ℕ) :
    v (pi^s)=((s:ℤ):WithTop ℤ) := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ,v.map_mul,ih,norm,←WithTop.coe_add]; norm_cast

theorem shift_digits (v : Val (K:=K)) (pi : K) (norm : v pi=(1:ℤ)) (s : ℕ)
    (r : ℤ) (xh x : K) :
    Error v r (xh/pi^s) (x/pi^s) ↔ Error v (r+s) xh x := by
  have val := public_power v pi norm s
  have nz : pi^s≠0 := by intro h; rw [h,v.map_zero] at val; exact WithTop.top_ne_coe val
  unfold Error
  rw [←sub_div]
  constructor
  · intro little
    have gained := at_mul v little (show At v (s:ℤ) (pi^s) from val.ge)
    simpa only [div_mul_cancel₀ _ nz] using gained
  · intro guarded
    simpa only [add_sub_cancel_right] using at_div v guarded val

def fieldOp (pi : K) (x : I→K) (g : Op I n) (old : Fin n→K) : K :=
  match g with
  | .input i => x i
  | .constant z => (z:K)
  | .ring .add i j => old i+old j
  | .ring .sub i j => old i-old j
  | .ring .mul i j => old i*old j
  | .shift i s => old i/pi^s

def sourceOK (v : Val (K:=K)) (r : ℤ) (x xh : I→K) : Op I n → Prop
  | .input i => Error v r (xh i) (x i)
  | _ => True

theorem fieldOp_error (g : Op I n) (v : Val (K:=K)) (pi : K) (norm : v pi=(1:ℤ))
    (r : ℤ) (nonneg : 0≤r) (x xh : I→K) (exact stored : Fin n→K)
    (low : ∀i,At v 0 (exact i))
    (digits : ∀i s,edge g i=some s → Error v (r+s) (stored i) (exact i))
    (inputs : sourceOK v r x xh g) :
    Error v r (fieldOp pi xh g stored) (fieldOp pi x g exact) := by
  cases g with
  | input i => exact inputs
  | constant z => exact error_refl v r _
  | ring o i j =>
    have l : Error v r (stored i) (exact i) := by simpa using digits i 0 (by simp [edge])
    have h : Error v r (stored j) (exact j) := by simpa using digits j 0 (by simp [edge])
    cases o with
    | add => simpa only [fieldOp,min_self] using add_error v l h
    | sub => simpa only [fieldOp,min_self] using sub_error v l h
    | mul => simpa only [fieldOp,add_zero,min_self] using mul_error v l h (low i) (low j) nonneg
  | shift i s => exact (shift_digits v pi norm s r ..).mpr (digits i s (by simp [edge]))

def fieldStored (p : Program (Op I) n) (pi : K) (xh : I→K) (round : ℕ→K→K) : Fin n→K :=
  p.run (fun {k} g old => round k (fieldOp pi xh g old))

def FieldData (target : ℕ) (v : Val (K:=K)) (pi : K) (x xh : I→K) (round : ℕ→K→K) :
    {n : ℕ} → (p : Program (Op I) n) → (Fin n→Option ℕ) → Prop
  | _,.empty,_ => True
  | k+1,.push p g,need => FieldData target v pi x xh round p (need∘Fin.succ) ∧
      ∀b,need 0=some b → sourceOK v ((target:ℤ)+b) x xh g ∧
        Error v ((target:ℤ)+b) (round k (fieldOp pi xh g (fieldStored p pi xh round)))
          (fieldOp pi xh g (fieldStored p pi xh round))

theorem all_live (p : Program (Op I) n) (v : Val (K:=K)) (pi : K) (norm : v pi=(1:ℤ))
    (target : ℕ) (need : Fin n→Option ℕ) (closed : Closed p need)
    (x xh : I→K) (round : ℕ→K→K)
    (integral : ∀i,At v 0 (p.run (fieldOp pi x) i))
    (data : FieldData target v pi x xh round p need) :
    ∀i b,need i=some b → Error v ((target:ℤ)+b) (fieldStored p pi xh round i) (p.run (fieldOp pi x) i) := by
  induction p with
  | empty => intro i; exact i.elim0
  | push p g ih =>
    have previous := ih (need∘Fin.succ) closed.1 (fun i => integral i.succ) data.1
    intro i b
    refine Fin.cases (fun h => ?_) (fun j h => previous j b h) i
    obtain ⟨inputs,rounded⟩ := data.2 b h
    apply error_trans v rounded
    apply fieldOp_error g v pi norm _ (by positivity) x xh _ _ (fun j => integral j.succ) _ inputs
    intro j s step
    obtain ⟨r,eq,le⟩ := closed.2 b h j s step
    exact error_mono v (by omega) (previous j r eq)

theorem field_output (p : Program (Op I) n) (v : Val (K:=K)) (pi : K) (norm : v pi=(1:ℤ))
    (target : ℕ) (out : Fin n) (x xh : I→K) (round : ℕ→K→K)
    (integral : ∀i,At v 0 (p.run (fieldOp pi x) i))
    (data : FieldData target v pi x xh round p (longest p out)) :
    Error v target (fieldStored p pi xh round out) (p.run (fieldOp pi x) out) := by
  simpa using all_live p v pi norm target _ (sweep_closed p (seed out)) x xh round integral data
    out 0 (longest_self p out)

end Paper7.NumericalPrecision.PublicPaths

#print axioms Paper7.NumericalPrecision.PublicPaths.shift_digits
#print axioms Paper7.NumericalPrecision.PublicPaths.field_output
