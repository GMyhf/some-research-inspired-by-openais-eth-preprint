import Paper7.GraphExactThreeNamed
import Paper7.GraphExactThreeRescale
import Paper7.GraphExactThreeAffineProgram

/-! Sparse supports are coordinate zero-specializations of the full graph.
The very same unconditionally generated complete-support formulas have
polynomial size and retain the original logarithmic exponent. -/
namespace Paper7.GraphExactThree.Graph
open PermanentEncoding HamiltonianPolynomial
open scoped BigOperators Classical
open Filter
variable {N:ℕ} (G:Fin N→Fin N→Bool)

def allowed (f:Supported (@full N)):Prop:=∀v,G v (f.val.val v)=true
def restriction : {f:Supported (@full N)//allowed G f}≃Supported G where
  toFun f:=⟨⟨f.val.val.val,f.property⟩,f.val.property⟩
  invFun f:=⟨⟨⟨f.val.val,fun _=>rfl⟩,f.property⟩,f.val.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem zero_specialization {R:Type*} [CommSemiring R] (X:Fin N×Fin N→R):
    polynomial (@full N) (fun e=>if G e.1 e.2 then X e else 0)=polynomial G X:=by
  classical
  let V:=Supported (@full N)
  have term (f:V):(∏v,if G v (f.val.val v) then X (v,f.val.val v) else 0)=
      if allowed G f then ∏v,X (v,f.val.val v) else 0:=by
    by_cases ok:allowed G f
    · simp [ok,show ∀v,G v (f.val.val v)=true from ok]
    · rw [if_neg ok]
      change ¬∀v,G v (f.val.val v)=true at ok
      push_neg at ok
      obtain ⟨v,h⟩:=ok
      exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg h)
  unfold polynomial
  simp_rw [term]
  rw [←Finset.sum_filter,Finset.sum_subtype _ (p:=allowed G) (by simp)]
  exact Fintype.sum_equiv (restriction G) _ _ (fun _=>rfl)

def size (N:ℕ):ℕ:=if h:0<N then let r:Fin N:=⟨0,h⟩
  names (@full N) r (Nat.clog 2 N)+(clauses (@full N) r (Nat.clog 2 N)).length else 0

theorem polynomial_size:∀ᶠ N:ℕ in atTop,N≤size N ∧ size N≤N^5:=by
  filter_upwards [eventually_ge_atTop 32000] with n hn
  have pos:0<n:=by omega
  obtain ⟨lo,hi⟩:=complete_measures (N:=n) pos
  rw [size,dif_pos pos]
  refine ⟨lo,hi.trans ?_⟩
  have cl:Nat.clog 2 n≤n:=(Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.le_of_lt (Nat.lt_two_pow_self))
  have small: n+1≤2*n:=by omega
  have p:=Nat.pow_le_pow_left small 2
  have a:=Nat.mul_le_mul (Nat.mul_le_mul_left 4000 p) ((Nat.add_le_add_right cl 1).trans small)
  have b:=Nat.mul_le_mul_right (n^3) hn
  have c:=Nat.mul_le_mul_left (n^4) (show 1≤n by omega)
  nlinarith only [a,b,c]

theorem family_transfer {fee gates:ℕ→ℕ} (d:ℕ) (c:ℝ) (hc:0<c)
    (conversion:∀ᶠ n:ℕ in atTop,fee n≤n^d)
    (lower:∀ᶠ n:ℕ in atTop,Real.exp (c*GraphExactThree.rate n)≤(fee n:ℝ)*gates n):
    ∀ᶠ n:ℕ in atTop,Real.exp ((c/(2*(5:ℝ)^2))*GraphExactThree.rate (size n))≤gates n:=
  GraphExactThree.transfer 5 d (by decide) c hc polynomial_size conversion lower

end Paper7.GraphExactThree.Graph
#print axioms Paper7.GraphExactThree.Graph.zero_specialization
#print axioms Paper7.GraphExactThree.Graph.family_transfer
