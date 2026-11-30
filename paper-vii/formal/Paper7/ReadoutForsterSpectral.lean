import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The real-sum spectral argument for the Walsh sign bound. A
projection of uniform diagonal r/N gives r^2≥N, with no convention
about the matrix operator norm or an assumed sign-rank inequality. -/

noncomputable section
namespace Paper7.ReadoutForster
open scoped BigOperators
variable {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I]

omit [DecidableEq I] in
theorem transpose_sum (M:I→J→ℝ) (x:I→ℝ) (y:J→ℝ) :
    (∑i,x i*∑j,M i j*y j)=∑j,(∑i,x i*M i j)*y j := by
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

def Orthogonal (H:I→I→ℝ) := ∀i k,∑j,H i j*H k j=if i=k then (Fintype.card I:ℝ) else 0

theorem energy (H:I→I→ℝ) (orth:Orthogonal H) (x:I→ℝ) :
    (∑j,(∑i,H i j*x i)^2)=(Fintype.card I:ℝ)*∑i,x i^2 := by
  classical
  let u := fun j => ∑i,H i j*x i
  have col (a:I) : (∑j,u j*H a j)=(Fintype.card I:ℝ)*x a := by
    change (∑j,(∑i,H i j*x i)*H a j)=_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑i,(∑j,H i j*H a j)*x i := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring
      _ = _ := by
        have inner (i:I) := orth i a
        simp only [inner,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change (∑j,u j^2)=_
  calc
    _ = ∑j,u j*∑i,H i j*x i := by simp [u,pow_two]
    _ = ∑i,(∑j,u j*H i j)*x i := transpose_sum _ _ _
    _ = _ := by simp [col,Finset.mul_sum,pow_two,mul_assoc]

structure UniformProjection (H:I→I→ℝ) (r:ℕ) where
  projection : I→I→ℝ
  witness : I→I→ℝ
  fixes : ∀i j,∑k,projection i k*witness k j=witness i j
  rows : ∀i,∑k,(projection i k)^2=(r:ℝ)/Fintype.card I
  unit : ∀j,∑i,(witness i j)^2=1
  signs : ∀i j,H i j*witness i j=|witness i j|

def UniformProjection.mass {H:I→I→ℝ} {r:ℕ} (F:UniformProjection H r) := ∑j,∑i,|F.witness i j|

omit [DecidableEq I] in
theorem UniformProjection.mass_lower {H:I→I→ℝ} {r:ℕ} (F:UniformProjection H r) :
    (Fintype.card I:ℝ)≤Real.sqrt ((r:ℝ)/Fintype.card I)*F.mass := by
  let q := Real.sqrt ((r:ℝ)/Fintype.card I)
  have upper (i j:I) : |F.witness i j|≤q := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (F.projection i) (fun k => F.witness k j)
    rw [F.fixes,F.rows,F.unit,mul_one] at cs
    have sq := Real.sq_sqrt (show 0≤(r:ℝ)/Fintype.card I by positivity)
    have pos := Real.sqrt_nonneg ((r:ℝ)/Fintype.card I)
    dsimp [q]; nlinarith only [cs,sq,pos,sq_abs (F.witness i j),abs_nonneg (F.witness i j)]
  have col (j:I) : 1≤q*∑i,|F.witness i j| := by
    rw [←F.unit j,Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    simpa [←sq_abs (F.witness i j),sq, mul_comm] using
      mul_le_mul_of_nonneg_right (upper i j) (abs_nonneg (F.witness i j))
  have total := Finset.sum_le_sum (s := (Finset.univ:Finset I)) (fun j _ => col j)
  simpa [mass,←Finset.mul_sum,q] using total

theorem UniformProjection.mass_upper {H:I→I→ℝ} {r:ℕ} (F:UniformProjection H r) (orth:Orthogonal H) [Nonempty I] :
    F.mass^2≤(Fintype.card I:ℝ)^2*r := by
  classical
  let N := (Fintype.card I:ℝ)
  let a (p:I×I) := ∑i,H i p.1*F.projection i p.2
  let b (p:I×I) := F.witness p.2 p.1
  have signed : F.mass=∑p:I×I,a p*b p := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro j _
    calc
      _ = ∑i,H i j*∑k,F.projection i k*F.witness k j := by simp only [F.fixes,F.signs]
      _ = _ := transpose_sum _ _ _
  have nb : (∑p:I×I,b p^2)=N := by simp [b,N,Fintype.sum_prod_type,F.unit]
  have pa : (∑p:I×I,a p^2)=N*r := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    calc
      _ = ∑k,N*∑i,(F.projection i k)^2 := by
        apply Finset.sum_congr rfl; intro k _; exact energy H orth (fun i => F.projection i k)
      _ = N*(∑i,∑k,(F.projection i k)^2) := by rw [←Finset.mul_sum,Finset.sum_comm]
      _ = _ := by
        simp only [F.rows,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        dsimp [N]
        field_simp
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [←signed,pa,nb] at cs
  exact cs.trans_eq (by dsimp [N]; ring)

theorem uniform_square {H:I→I→ℝ} {r:ℕ} [Nonempty I] (F:UniformProjection H r) (orth:Orthogonal H) :
    Fintype.card I≤r^2 := by
  let N := (Fintype.card I:ℝ)
  let q := Real.sqrt ((r:ℝ)/N)
  have np : 0<N := by dsimp [N]; positivity
  have lower : N≤q*F.mass := F.mass_lower
  have sqLow := pow_le_pow_left₀ np.le lower 2
  rw [mul_pow,show q^2=(r:ℝ)/N from Real.sq_sqrt (by positivity)] at sqLow
  have upper : F.mass^2≤N^2*r := F.mass_upper orth
  have together := sqLow.trans (mul_le_mul_of_nonneg_left upper (show 0≤(r:ℝ)/N by positivity))
  have cancel : (r:ℝ)/N*(N^2*r)=N*r^2 := by field_simp
  rw [cancel,pow_two] at together
  have last : (Fintype.card I:ℝ)≤(r:ℝ)^2 := le_of_mul_le_mul_left together np
  exact_mod_cast last

end Paper7.ReadoutForster

#print axioms Paper7.ReadoutForster.uniform_square
