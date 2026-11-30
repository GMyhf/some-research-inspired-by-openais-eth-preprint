import Paper7.CircuitLanguageBudgets

/-! Closure rules for real computations charged by a polynomial in
exponentially many encountered candidates. The original input length
and exact root are the only asymptotic parameters. -/
namespace Paper7.CircuitLanguages.Preparation.SparseEnvelope
open ReductionLanguages
def Bound (k : ℕ) (T : ℕ→ℕ) := ∃a b : ℕ,∀n,T n≤2^(a+b*(Fields.root k n+1))

theorem constant (k c : ℕ) : Bound k (fun _=>c) :=
  ⟨c,0,fun n=>by simpa using (Nat.lt_two_pow_self (n:=c)).le⟩
theorem below {f g : ℕ→ℕ} {k : ℕ} (big : Bound k g) (le : ∀n,f n≤g n) : Bound k f := by
  obtain ⟨a,b,h⟩:=big;exact ⟨a,b,fun n=>(le n).trans (h n)⟩
theorem add {k : ℕ} {f g : ℕ→ℕ} (x : Bound k f) (y : Bound k g) : Bound k (fun n=>f n+g n) := by
  obtain ⟨a,b,h⟩:=x;obtain ⟨c,d,j⟩:=y
  refine ⟨a+c+1,b+d,fun n=>?_⟩
  let m:=Fields.root k n+1
  let E:=a+c+(b+d)*m
  have lhs : f n≤2^E:=(h n).trans (Nat.pow_le_pow_right (by decide) (by dsimp only [E,m];nlinarith))
  have rhs : g n≤2^E:=(j n).trans (Nat.pow_le_pow_right (by decide) (by dsimp only [E,m];nlinarith))
  change f n+g n≤_
  rw [show a+c+1+(b+d)*(Fields.root k n+1)=E+1 by dsimp [E,m];omega,pow_succ];omega

theorem mul {k : ℕ} {f g : ℕ→ℕ} (x : Bound k f) (y : Bound k g) : Bound k (fun n=>f n*g n) := by
  obtain ⟨a,b,h⟩:=x;obtain ⟨c,d,j⟩:=y
  refine ⟨a+c,b+d,fun n=>?_⟩
  have p:=Nat.mul_le_mul (h n) (j n)
  rw [←pow_add] at p
  exact p.trans_eq (congrArg (fun e:ℕ=>2^e) (by ring))
theorem pow {k : ℕ} {f : ℕ→ℕ} (scale : Bound k f) (e : ℕ) : Bound k (fun n=>f n^e) := by
  induction e with
  | zero=>simpa using constant k 1
  | succ i ih=>simpa only [pow_succ] using mul ih scale

theorem poly {k : ℕ} {f g : ℕ→ℕ} (scale : Bound k f) (cost : PolyBound g) : Bound k (g ∘ f) := by
  obtain ⟨c,d,cap⟩:=cost
  exact below (mul (constant k c) (pow (add scale (constant k 1)) d)) (fun n=>cap (f n))

theorem power (k : ℕ) : Bound k (fun n=>2^(Fields.root k n)) :=
  ⟨0,1,fun n=>Nat.pow_le_pow_right (by decide) (by omega)⟩
theorem root (k : ℕ) : Bound k (Fields.root k) := below (power k) (fun n=>(Nat.lt_two_pow_self (n:=Fields.root k n)).le)
theorem original (k : ℕ) : Bound k id:=below (pow (root k) (k+1)) (fun n=>(Fields.minima k n).1)
theorem quantity (k : ℕ) : Bound k (fun n=>Sparse.quantity n (Fields.root k n)) :=
  add (mul (original k) (power k)) (constant k 1)
theorem candidates (k : ℕ) : Bound k (fun n=>Sparse.limit (Sparse.quantity n (Fields.root k n))) :=
  below (mul (constant k 69696) (pow (add (quantity k) (constant k 1)) 4)) (fun _=>Sparse.polynomial_limit _)
end Paper7.CircuitLanguages.Preparation.SparseEnvelope
#print axioms Paper7.CircuitLanguages.Preparation.SparseEnvelope.candidates
