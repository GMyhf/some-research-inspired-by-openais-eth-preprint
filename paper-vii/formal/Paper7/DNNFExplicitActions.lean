import Paper7.DNNFExplicitQuadrants
import Paper7.DNNFExplicitFourier

/-! All eight outward shear labels are actual invertible modular maps.
Fourier transport uses their transposes and inverses explicitly. -/
namespace Paper7.DNNF.Explicit
open scoped BigOperators ComplexConjugate
open Complex ZMod
variable {N : ℕ} [NeZero N]

def rotateM (j : Fin 4) (z : Square N) : Square N := match j.val with
  | 0=>z
  | 1=>(-z.2,z.1)
  | 2=>(-z.1,-z.2)
  | _=>(z.2,-z.1)

def unrotateM (j : Fin 4) (z : Square N) : Square N := match j.val with
  | 0=>z
  | 1=>(z.2,-z.1)
  | 2=>(-z.1,-z.2)
  | _=>(-z.2,z.1)

def shearM (b : Bool) (z : Square N) : Square N := if b then (z.1+z.2,z.2) else (z.1,z.1+z.2)
def unshearM (b : Bool) (z : Square N) : Square N := if b then (z.1-z.2,z.2) else (z.1,z.2-z.1)

def outwardM (j : Fin 4) (b : Bool) (z : Square N) := rotateM j (shearM b (unrotateM j z))
def undoM (j : Fin 4) (b : Bool) (z : Square N) := rotateM j (unshearM b (unrotateM j z))

def outwardEquiv (j : Fin 4) (b : Bool) : Square N≃Square N where
  toFun:=outwardM j b
  invFun:=undoM j b
  left_inv z:=by
    fin_cases j <;> cases b <;> apply Prod.ext <;>
      simp [outwardM,undoM,rotateM,unrotateM,shearM,unshearM]
  right_inv z:=by
    fin_cases j <;> cases b <;> apply Prod.ext <;>
      simp [outwardM,undoM,rotateM,unrotateM,shearM,unshearM]

theorem kernel_transport (j : Fin 4) (b : Bool) (v k : Square N) :
    kernel (outwardM j b v) (undoM j (!b) k)=kernel v k := by
  fin_cases j <;> cases b <;>
    simp only [kernel,outwardM,undoM,rotateM,unrotateM,shearM,unshearM,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false]
  all_goals (congr 1; ring)

theorem transform_shear (f : Square N→ℂ) (j : Fin 4) (b : Bool) (k : Square N) :
    transform (fun v=>f (outwardM j b v)) k=transform f (undoM j (!b) k) := by
  simp only [transform_formula]
  apply Fintype.sum_equiv (outwardEquiv j b)
  intro v
  rw [show (outwardEquiv j b) v=outwardM j b v from rfl,kernel_transport]

theorem energy_reindex (f : Square N→ℂ) (e : Square N≃Square N) :
    energy (f ∘ e)=energy f := Fintype.sum_equiv e _ _ (fun _=>rfl)

theorem energy_inverse_difference (f : Square N→ℂ) (e : Square N≃Square N) :
    energy (fun z=>f z-f (e.symm z))=energy (fun z=>f z-f (e z)) := by
  calc
    energy (fun z=>f z-f (e.symm z))=energy (fun z=>f (e z)-f z):=by
      simpa only [Function.comp_def,Equiv.symm_apply_apply] using
        (energy_reindex (fun z=>f z-f (e.symm z)) e).symm
    _=energy (fun z=>f z-f (e z)):=by
      apply Finset.sum_congr rfl
      intro z _
      rw [←normSq_neg (f z-f (e z)),neg_sub]

noncomputable def shearEnergy (f : Square N→ℂ) (j : Fin 4) (b : Bool) :=
  energy (fun z=>f z-f (outwardM j b z))

theorem shear_parseval (f : Square N→ℂ) (j : Fin 4) (b : Bool) :
    shearEnergy (transform f) j b=(N:ℝ)^2*shearEnergy f j (!b) := by
  have h:=transform_mass (fun z=>f z-f (outwardM j (!b) z))
  rw [transform_sub] at h
  simp_rw [transform_shear,Bool.not_not] at h
  change energy (fun z=>transform f z-transform f ((outwardEquiv j b).symm z))=_ at h
  rw [energy_inverse_difference] at h
  exact h

def shift (b : Bool) (z : Square N) : Square N := if b then (z.1+1,z.2) else (z.1,z.2+1)

def shiftEquiv (b : Bool) : Square N≃Square N where
  toFun:=shift b
  invFun z:=if b then (z.1-1,z.2) else (z.1,z.2-1)
  left_inv z:=by cases b <;> simp [shift]
  right_inv z:=by cases b <;> simp [shift]

def coordinate (b : Bool) (k : Square N) := if b then k.1 else k.2

theorem kernel_shift (b : Bool) (v k : Square N) :
    stdAddChar (coordinate b k)*kernel (shift b v) k=kernel v k := by
  rw [kernel,←AddChar.map_add_eq_mul]
  unfold kernel
  congr 1
  cases b <;> simp only [coordinate,shift,Bool.false_eq_true,if_false,if_true] <;> ring

theorem transform_shift (f : Square N→ℂ) (b : Bool) (k : Square N) :
    transform (fun v=>f (shift b v)) k=stdAddChar (coordinate b k)*transform f k := by
  rw [transform_formula,transform_formula,Finset.mul_sum]
  apply Fintype.sum_equiv (shiftEquiv b)
  intro v
  rw [show (shiftEquiv b) v=shift b v from rfl,←mul_assoc,kernel_shift]

noncomputable def shiftEnergy (f : Square N→ℂ) (b : Bool) := energy (fun z=>f z-f (shift b z))

theorem shift_parseval (f : Square N→ℂ) (b : Bool) :
    (∑k,normSq (1-stdAddChar (coordinate b k))*normSq (transform f k))=
      (N:ℝ)^2*shiftEnergy f b := by
  have h:=transform_mass (fun z=>f z-f (shift b z))
  rw [transform_sub] at h
  simp_rw [transform_shift] at h
  unfold energy at h
  simp_rw [←one_sub_mul,map_mul] at h
  exact h

#print axioms shear_parseval
#print axioms shift_parseval
end Paper7.DNNF.Explicit
