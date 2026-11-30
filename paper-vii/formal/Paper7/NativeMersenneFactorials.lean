import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! The binary defect of a factorial is its bit count. Among the
integers below 2^j its unique maximum occurs at the Mersenne integer.
Every nonconstant row perturbation therefore gains a full binary place. -/
namespace Paper7.NativeMersenne

noncomputable def order (n:ℕ):ℕ:=padicValNat 2 n.factorial
noncomputable def defect (n:ℕ):ℕ:=n-order n

theorem bit_order (n b:ℕ) (bit:b<2):order (2*n+b)=order n+n:=by
  unfold order;rw [padicValNat_factorial_mul_add n bit,padicValNat_factorial_mul]

theorem bounded_order (n:ℕ):order n≤n:=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    rcases n.eq_zero_or_pos with rfl|pos
    · simp [order]
    · have small:n/2<n:=Nat.div_lt_self pos (by decide)
      have h:=bit_order (n/2) (n%2) (Nat.mod_lt _ (by decide))
      rw [Nat.div_add_mod] at h;have prev:=ih _ small;omega

theorem bit_defect (n b:ℕ) (bit:b<2):defect (2*n+b)=defect n+b:=by
  unfold defect;rw [bit_order n b bit];have h:=bounded_order n;omega

theorem last_defect (j:ℕ):defect (2^j-1)=j:=by
  induction j with
  | zero=>simp [defect]
  | succ j ih=>
    have nz:=Nat.two_pow_pos j
    have id:(2:ℕ)^(j+1)-1=2*(2^j-1)+1:=by rw [pow_succ];omega
    rw [id,bit_defect _ _ (by decide),ih]

theorem largest_defect (j n:ℕ) (bound:n<2^j):
    defect n≤j ∧ (defect n=j→n=2^j-1):=by
  induction j generalizing n with
  | zero=>
    have z:n=0:=by simpa using bound
    subst n;simp [defect]
  | succ j ih=>
    have lim:n/2<2^j:=by rw [pow_succ] at bound;omega
    obtain ⟨small,last⟩:=ih _ lim
    have bit:=Nat.mod_lt n (by decide:0<2)
    have eq:=bit_defect (n/2) (n%2) bit
    rw [Nat.div_add_mod] at eq
    refine ⟨by omega,?_⟩;intro top
    have old:=last (by omega);have pos:=Nat.two_pow_pos j;rw [pow_succ];omega

theorem perturbation (j r:ℕ) (pos:0<r) (limit:r≤2^j-1):
    order (2^j-1)<r+order (2^j-1-r):=by
  let k:=2^j-1;let n:=k-r
  have nonneg:=Nat.two_pow_pos j
  have smaller:n<k:=by dsimp only [n,k];omega
  have cap:n<2^j:=by dsimp only [k] at smaller;omega
  obtain ⟨small,only_⟩:=largest_defect j n cap
  have below:defect n<j:=by by_contra! bad;have eq:=only_ (by omega);change n=k at eq;omega
  have root:defect k=j:=last_defect j
  have a:=bounded_order k;have b:=bounded_order n
  change order k<r+order n
  unfold defect at root below;unfold n at *;omega

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.perturbation
