import Paper7.FinitePrecisionHermiteInteger

/-! Executable dense arrays for the low coefficients of an explicitly
generated integer expression. At a multiplication, both child arrays
are materialized once and each output reads its exact antidiagonal. -/

namespace Paper7.HermiteEmitter

open Polynomial Finset
open scoped Polynomial BigOperators

inductive Expr where
  | symbol | value (z:ℤ)
  | add (left right:Expr) | sub (left right:Expr) | mul (left right:Expr)
deriving Inhabited

namespace Expr

noncomputable def poly : Expr→ℤ[X]
  | .symbol=>X | .value z=>C z | .add p q=>p.poly+q.poly | .sub p q=>p.poly-q.poly | .mul p q=>p.poly*q.poly

def scalar (v:ℤ) : Expr→ℤ
  | .symbol=>v | .value z=>z | .add p q=>p.scalar v+q.scalar v | .sub p q=>p.scalar v-q.scalar v | .mul p q=>p.scalar v*q.scalar v

@[simp] theorem scalar_spec (P:Expr) (v:ℤ) : P.scalar v=P.poly.eval v := by
  induction P <;> simp [scalar,poly , *]

def nodes : Expr→ℕ
  | .symbol | .value _=>1
  | .add p q | .sub p q | .mul p q=>p.nodes+q.nodes+1

def power (P:Expr) : ℕ→Expr
  | 0=>.value 1
  | m+1=>.mul (power P m) P

@[simp] theorem poly_power (P:Expr) (m:ℕ) : (P.power m).poly=P.poly^m := by
  induction m <;> simp [power,poly,pow_succ , *]

theorem power_size (P:Expr) (m:ℕ) : (P.power m).nodes=m*(P.nodes+1)+1 := by
  induction m <;> simp [power,nodes,Nat.succ_mul , *];omega

abbrev Dense (J:ℕ):=Vector ℤ J

def get {J:ℕ} (p:Dense J) (i:ℕ) : ℤ := if h:i<J then p[i] else 0

def dense (J:ℕ) : Expr→Dense J
  | .symbol=>Vector.ofFn (fun i=>if i.val=1 then 1 else 0)
  | .value z=>Vector.ofFn (fun i=>if i.val=0 then z else 0)
  | .add p q=>let l:=p.dense J;let r:=q.dense J;Vector.ofFn (fun i=>l[i.val]+r[i.val])
  | .sub p q=>let l:=p.dense J;let r:=q.dense J;Vector.ofFn (fun i=>l[i.val]-r[i.val])
  | .mul p q=>let l:=p.dense J;let r:=q.dense J;Vector.ofFn (fun i=>
      ∑j∈range (i.val+1),get l j*get r (i.val-j))

@[simp] theorem get_lt {J:ℕ} (v:Dense J) {j:ℕ} (hj:j<J) : get v j=v[j] := dif_pos hj

theorem dense_spec (P:Expr) (J:ℕ) (i:Fin J) : (P.dense J)[i.val]=P.poly.coeff i.val := by
  induction P generalizing i with
  | symbol=>simp [dense,poly,coeff_X,eq_comm]
  | value z=>simp only [dense,Vector.getElem_ofFn,poly,coeff_C]
  | add p q ih jh=>simp [dense,poly,ih,jh]
  | sub p q ih jh=>simp [dense,poly,ih,jh]
  | mul p q ih jh=>
    simp only [dense,Vector.getElem_ofFn,poly,coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l r=>p.poly.coeff l*q.poly.coeff r) i.val]
    apply sum_congr rfl;intro j hj
    have h1:j<J:=(Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt i.isLt
    have h2:i.val-j<J:=(Nat.sub_le ..).trans_lt i.isLt
    rw [get_lt _ h1,get_lt _ h2]
    exact congrArg₂ (·*·) (ih ⟨j,h1⟩) (jh ⟨i.val-j,h2⟩)

/-- The loops in dense carry two scalar arithmetic operations per
visited convolution pair, and one per coordinate of a sum or difference. -/
def arithmetic (J:ℕ) : Expr→ℕ
  | .symbol | .value _=>0
  | .add p q | .sub p q=>p.arithmetic J+q.arithmetic J+J
  | .mul p q=>p.arithmetic J+q.arithmetic J+∑i∈range J,2*(i+1)

theorem arithmetic_bound (P:Expr) (J:ℕ) : P.arithmetic J≤2*P.nodes*(J+1)^2 := by
  have ct:(∑i∈range J,2*(i+1))≤2*(J+1)^2 := by
    calc
      _≤∑_i∈range J,2*J:=sum_le_sum (fun i hi=>by have:=mem_range.mp hi;omega)
      _≤_:=by simp;nlinarith
  induction P with
  | symbol | value _=>simp [arithmetic]
  | add p q ih jh | sub p q ih jh=>simp only [arithmetic,nodes];nlinarith [sq_nonneg (J:ℤ)]
  | mul p q ih jh=>simp only [arithmetic,nodes];nlinarith

def unroll {J:ℕ} (p:Dense J) (v:ℤ) : ℤ := ∑i∈range J,get p i*v^i

theorem low_eval (P:Expr) (J:ℕ) (v:ℤ) : unroll (P.dense J) v=(NativeBasis.cut J P.poly).eval v := by
  classical
  let Q:=NativeBasis.cut J P.poly
  have low (j:ℕ) (hj:j<J) : Q.coeff j=P.poly.coeff j := by
    rw [show Q=P.poly-X^J*(P.poly /ₘ X^J) from modByMonic_eq_sub_mul_div _ ((monic_X).pow _)]
    rw [coeff_sub,coeff_X_pow_mul',if_neg (by omega),sub_zero]
  by_cases empty:J=0
  · subst J;simp [unroll,NativeBasis.cut]
  have height:Q.natDegree<J:=by
    by_cases z:Q=0
    · simp [z];omega
    · exact (natDegree_lt_iff_degree_lt z).mpr ((degree_modByMonic_lt _ ((monic_X).pow _)).trans_eq (degree_X_pow J))
  rw [show NativeBasis.cut J P.poly=Q from rfl,eval_eq_sum_range' height,unroll]
  apply sum_congr rfl;intro j hj
  rw [low j (mem_range.mp hj),get_lt _ (mem_range.mp hj)]
  exact congrArg (fun z=>z*v^j) (dense_spec P J ⟨j,mem_range.mp hj⟩)

#print axioms dense_spec
#print axioms arithmetic_bound
#print axioms low_eval

end Expr
end Paper7.HermiteEmitter
