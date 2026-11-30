import Paper7.QuantumCyclotomicHeight

/-! Exact comparison in Z[sqrt(2)]. For opposite signs this procedure
uses signed integer squares. It also represents fixed-depth scaled
prefix thresholds without computing a quotient. -/
namespace Paper7.QuantumSurd
structure Pair where
  a:ℤ
  b:ℤ
  deriving DecidableEq
noncomputable def value (x:Pair):ℝ:=x.a+x.b*Real.sqrt 2
def sub (x y:Pair):Pair:=⟨x.a-y.a,x.b-y.b⟩
def scale (k:ℕ) (x:Pair):Pair:=⟨k*x.a,k*x.b⟩
def nonneg (x:Pair):Bool:=
  if 0≤x.a then if 0≤x.b then true else decide (2*x.b^2≤x.a^2)
  else if 0≤x.b then decide (x.a^2≤2*x.b^2) else false
theorem exact_ (x:Pair):nonneg x=true ↔ 0≤value x:=by
  let a:ℝ:=x.a;let b:ℝ:=x.b;let r:=Real.sqrt 2
  have rr:r^2=2:=QuantumCyclotomic.root_sq
  have rp:0<r:=Real.sqrt_pos.mpr (by norm_num)
  have square:(b*r)^2=2*b^2:=by rw [mul_pow,rr];ring
  have sl (u v:ℝ) (uu:0≤u) (vv:0≤v):u^2≤v^2 ↔ u≤v:=sq_le_sq₀ uu vv
  change nonneg x=true ↔ 0≤a+b*r
  unfold nonneg;split
  · next ha=>
    have A:0≤a:=by dsimp [a];exact_mod_cast ha
    split
    · next hb=>have B:0≤b:=by dsimp [b];exact_mod_cast hb
               simp [add_nonneg A (mul_nonneg B rp.le)]
    · next hb=>
      have B:b<0:=by dsimp [b];exact_mod_cast lt_of_not_ge hb
      have test:(2*x.b^2≤x.a^2) ↔ 2*b^2≤a^2:=by dsimp [a,b];norm_cast
      rw [decide_eq_true_eq,test,←square,←neg_sq (b*r),sl _ _ (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg B.le rp.le)) A];constructor <;>intro h <;>linarith
  · next ha=>
    have A:a<0:=by dsimp [a];exact_mod_cast lt_of_not_ge ha
    split
    · next hb=>
      have B:0≤b:=by dsimp [b];exact_mod_cast hb
      have test:(x.a^2≤2*x.b^2) ↔ a^2≤2*b^2:=by dsimp [a,b];norm_cast
      rw [decide_eq_true_eq,test,←square,←neg_sq a,sl _ _ (neg_nonneg.mpr A.le) (mul_nonneg B rp.le)];constructor <;>intro h <;>linarith
    · next hb=>
      have B:b<0:=by dsimp [b];exact_mod_cast lt_of_not_ge hb
      simp [not_le.mpr (add_neg A (mul_neg_of_neg_of_pos B rp))]
theorem value_sub (x y:Pair):value (sub x y)=value x-value y:=by simp [value,sub];ring
theorem value_scale (k:ℕ) (x:Pair):value (scale k x)=k*value x:=by simp [value,scale];ring
def compare (x y:Pair):Bool:=nonneg (sub y x)
theorem compared (x y:Pair):compare x y=true ↔ value x≤value y:=by rw [compare,exact_,value_sub,sub_nonneg]
theorem vanishing (x:Pair):value x=0 ↔ x=⟨0,0⟩:=by
  constructor
  · intro h;obtain ⟨a,b⟩:=QuantumCyclotomic.independent x.a x.b h;cases x;congr
  · rintro rfl;simp [value]
#print axioms compared
end Paper7.QuantumSurd
