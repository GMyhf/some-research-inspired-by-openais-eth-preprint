import Paper7.NormalBarrierRecordMatching

/-! A real orthogonal two-by-two certificate tensorizes. It computes
the stronger 4/3 base for unique records, or arbitrary exact real
signed local functions measured by their true second moments. -/

noncomputable section
namespace Paper7.NormalBarrier.Records
open scoped BigOperators
variable {I:Type} [Fintype I] [DecidableEq I]

def amp (b:Bool) : ℝ := (if b then Real.sqrt 2 else 1)/Real.sqrt 3
def block (a b:Bool) : ℝ := (if a=b then (if a then 1 else -1) else Real.sqrt 2)/Real.sqrt 3

theorem amp_sq (b:Bool) : amp b^2=coin (1/3) b := by
  cases b <;> norm_num [amp,coin,div_pow,Real.sq_sqrt]
theorem block_rows (a c:Bool) : (∑b:Bool,block a b*block c b)=if a=c then 1 else 0 := by
  have three : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have two : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have pos : Real.sqrt 3≠0 := by positivity
  cases a <;> cases c <;> simp [block] <;> field_simp <;> nlinarith only [two,three]

theorem block_accept :
    (∑z:Bool×Bool,amp z.1*block z.1 z.2*amp z.2*ind (z.1=true ∨ z.2=true))=2/Real.sqrt 3 := by
  have three : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have two : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have pos : Real.sqrt 3≠0 := by positivity
  simp [Fintype.sum_prod_type,block,ind,amp]
  field_simp; nlinarith only [two,three]

def scale (x:I→Bool) := ∏i,amp (x i)
def tensor (x y:I→Bool) := ∏i,block (x i) (y i)

omit [DecidableEq I] in
theorem scale_sq (x:I→Bool) : scale x^2=mu (1/3) x := by simp only [scale,←Finset.prod_pow,amp_sq,mu]

theorem tensor_rows (x z:I→Bool) : (∑y,tensor x y*tensor z y)=if x=z then 1 else 0 := by
  simp only [tensor,←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i b => block (x i) b*block (z i) b)]
  simp only [block_rows]
  by_cases h:x=z
  · simp [h]
  · obtain ⟨i,ne⟩ := Function.ne_iff.mp h
    rw [if_neg h]; exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg ne)

def pairing (f g:(I→Bool)→ℝ) := ∑x,∑y,(scale x*f x)*tensor x y*(scale y*g y)
def moment (f:(I→Bool)→ℝ) := ∑x,mu (1/3) x*f x^2

theorem energy {A:Type*} [Fintype A] [DecidableEq A] (K:A→A→ℝ)
    (orth:∀x z,(∑y,K x y*K z y)=if x=z then 1 else 0) (f:A→ℝ) :
    (∑y,(∑x,K x y*f x)^2)=∑x,f x^2 := by
  let u (y:A) := ∑x,K x y*f x
  have recover (x:A) : (∑y,u y*K x y)=f x := by
    simp only [u,Finset.sum_mul]; rw [Finset.sum_comm]
    calc
      _ = ∑a,(∑y,K a y*K x y)*f a := by simp only [Finset.sum_mul,mul_right_comm]
      _ = _ := by simp [orth,ite_mul]
  calc
    _ = ∑y,u y*∑x,K x y*f x := by simp only [sq,u]
    _ = ∑x,(∑y,u y*K x y)*f x := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]; exact Finset.sum_comm
    _ = _ := by simp only [recover,sq]

theorem pair_bound (f g:(I→Bool)→ℝ) : |pairing f g|≤Real.sqrt (moment f*moment g) := by
  let a (x:I→Bool) := scale x*f x
  let b (y:I→Bool) := scale y*g y
  let u (y:I→Bool) := ∑x,tensor x y*a x
  have mat : pairing f g=∑y,u y*b y := by
    simp only [pairing,u,a,b,Finset.sum_mul]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl
    intro _ _; apply Finset.sum_congr rfl; intro _ _; ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u b
  have eu : (∑y,u y^2)=∑x,a x^2 := energy tensor tensor_rows a
  rw [eu,←mat] at h
  simp only [a,b,mul_pow,scale_sq] at h
  exact Real.abs_le_sqrt h

theorem target_pair :
    (∑x:I→Bool,∑y:I→Bool,scale x*tensor x y*scale y*ind (good x y))=(2/Real.sqrt 3)^Fintype.card I := by
  rw [←Fintype.sum_prod_type (fun z:(I→Bool)×(I→Bool) => scale z.1*tensor z.1 z.2*scale z.2*ind (good z.1 z.2)),
    ←Equiv.sum_comp (zip I Bool Bool)]
  simp only [zip,Equiv.coe_fn_mk,scale,tensor,good,ind_forall,←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (_:I) (z:Bool×Bool) => amp z.1*block z.1 z.2*amp z.2*ind (z.1=true ∨ z.2=true))]
  simp only [block_accept,Finset.prod_const,Finset.card_univ]

theorem moment_nonneg (f:(I→Bool)→ℝ) : 0≤moment f :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (mu_nonneg (by norm_num) (by norm_num) _) (sq_nonneg _))

theorem signed_unique {J:Type} [Fintype J] (f g:J→(I→Bool)→ℝ)
    (eq:∀x y,(∑j,f j x*g j y)=ind (good x y)) :
    (4/3:ℝ)^Fintype.card I≤(∑j,moment (f j))*(∑j,moment (g j)) := by
  have target := target_pair (I := I)
  rw [show (∑x,∑y,scale x*tensor x y*scale y*ind (good x y))=∑j,pairing (f j) (g j) by
    simp_rw [←eq,Finset.mul_sum]; unfold pairing
    rw [Finset.sum_comm (γ := J)]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro y _; ring] at target
  have h := (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (le_abs_self _).trans (pair_bound (f j) (g j)))).trans
    (Fourier.root_sum _ _ (fun j => moment_nonneg (f j)) (fun j => moment_nonneg (g j)))
  rw [target] at h
  have pow := pow_le_pow_left₀ (by positivity : 0≤(2/Real.sqrt 3)^Fintype.card I) h 2
  rw [Real.sq_sqrt (mul_nonneg (Finset.sum_nonneg (fun j _ => moment_nonneg (f j))) (Finset.sum_nonneg (fun j _ => moment_nonneg (g j))))] at pow
  rw [←pow_mul,Nat.mul_comm,pow_mul] at pow
  norm_num [div_pow,Real.sq_sqrt] at pow ⊢
  exact pow

end Paper7.NormalBarrier.Records

#print axioms Paper7.NormalBarrier.Records.signed_unique
