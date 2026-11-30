import Paper7.FinitePrecisionPromiseStages

/-! Every exact dyadic linear map of table spaces induces a genuine linear
map on fixed-width word tables. This allows a failed coordinate to be
returned as a linear functional on the entire raw output alphabet. -/

namespace Paper7.PromisePrecision

open FinitePrecision
open TruncatedProbeMenu (Base reduce)

variable {S T : Type*}

noncomputable def reduceVec (p:ℕ) (x:S→Base) : S→Word p := fun s=>reduce p (x s)
def liftVec (p:ℕ) (f:S→Word p) : S→Base := fun s=>(f s).val

@[simp] theorem reduce_lift (p:ℕ) (f:S→Word p) : reduceVec p (liftVec p f)=f := by
  funext s;simp [reduceVec,liftVec]

@[simp] theorem reduceVec_add (p:ℕ) (x y:S→Base) : reduceVec p (x+y)=reduceVec p x+reduceVec p y := by
  funext s;exact map_add _ _ _

@[simp] theorem reduceVec_sub (p:ℕ) (x y:S→Base) : reduceVec p (x-y)=reduceVec p x-reduceVec p y := by
  funext s;exact map_sub _ _ _

@[simp] theorem reduceVec_smul (p:ℕ) (a:Base) (x:S→Base) : reduceVec p (a • x)=reduce p a •reduceVec p x := by
  funext s;exact map_mul _ _ _

theorem equal_reductions {p:ℕ} {x y:S→Base} : reduceVec p x=reduceVec p y ↔ ∃v,x-y=scale p v := by
  constructor
  · intro e
    have hd (s:S) : (2:Base)^p∣x s-y s :=
      (reduce_zero_iff _ _).mp (by rw [map_sub];exact sub_eq_zero.mpr (congrFun e s))
    choose v hv using hd
    exact ⟨v,funext hv⟩
  · rintro ⟨v,h⟩
    funext s
    apply sub_eq_zero.mp
    change reduce p (x s)-reduce p (y s)=0
    rw [←map_sub,reduce_zero_iff]
    exact ⟨v s,congrFun h s⟩

theorem linear_congruence (L:(S→Base)→ₗ[Base](T→Base)) {p:ℕ} {x y:S→Base}
    (h:reduceVec p x=reduceVec p y) : reduceVec p (L x)=reduceVec p (L y) := by
  obtain ⟨v,e⟩:=equal_reductions.mp h
  apply equal_reductions.mpr
  refine ⟨L v,?_⟩
  rw [←map_sub,e]
  exact map_smul L ((2:Base)^p) v

noncomputable def wordMap (L:(S→Base)→ₗ[Base](T→Base)) (p:ℕ) : (S→Word p)→ₗ[Word p](T→Word p) where
  toFun f:=reduceVec p (L (liftVec p f))
  map_add' x y:=by
    have h : reduceVec p (liftVec p (x+y))=reduceVec p (liftVec p x+liftVec p y) := by simp
    exact (linear_congruence L h).trans (by rw [map_add,reduceVec_add])
  map_smul' k x:=by
    have h : reduceVec p (liftVec p (k • x))=reduceVec p ((k.val:Base) • liftVec p x) := by simp
    exact (linear_congruence L h).trans (by rw [map_smul,reduceVec_smul];simp)

theorem wordMap_reduce (L:(S→Base)→ₗ[Base](T→Base)) (p:ℕ) (x:S→Base) :
    wordMap L p (reduceVec p x)=reduceVec p (L x) :=
  linear_congruence L (reduce_lift p _)

theorem reduce_value_dvd {a p:ℕ} (h:a≤p) (z:Base) :
    2^a∣(reduce p z).val ↔ (2:Base)^a∣z := by
  rw [←reduce_zero_iff,←reduce_narrow h,EffectivePrecision.narrow_val,ZMod.natCast_eq_zero_iff]

theorem shift_annihilator (p d:ℕ) (hd:d≤p) (z:Word p) :
    (2:Word p)^(p-d)*z=0 ↔ 2^d∣z.val := by
  have he : (2:Word p)^(p-d)*z=((2^(p-d)*z.val:ℕ):Word p) := by simp
  rw [he,ZMod.natCast_eq_zero_iff]
  conv_lhs => lhs;rw [←Nat.sub_add_cancel hd,pow_add]
  exact Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos (p-d))

#print axioms equal_reductions
#print axioms wordMap_reduce
#print axioms shift_annihilator

end Paper7.PromisePrecision
