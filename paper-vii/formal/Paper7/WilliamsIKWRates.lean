import Paper7.WilliamsIKWGeneratorInput
import Paper7.WilliamsIKWReconstruction
import Paper7.WilliamsIKWSixthAdvice

noncomputable section
namespace Paper7.WilliamsIKW.Rates
open Filter ReductionLanguages WilliamsHierarchy WilliamsCertificate
open Generator
def next (n:ℕ):ℕ:=Classical.choose (Moduli.prime_between n)
theorem modulus (n:ℕ):(next n).Prime ∧ n<next n ∧ next n≤2*(n+16)^2:=Classical.choose_spec (Moduli.prime_between n)
theorem prime_poly {f:ℕ→ℕ} (small:PolyBound f):PolyBound (next∘f):=by
  have g:PolyBound (fun n=>2*(f n+16)^2):=by
    repeat' first|exact small|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul
  obtain ⟨K,d,upper⟩:=g;exact ⟨K,d,fun n=>(modulus _).2.2.trans (upper n)⟩
theorem field_poly (p:Polynomial) {f:ℕ→ℕ} (small:PolyBound f):PolyBound (p.at_∘f):=by
  exact PolyBound.mul (PolyBound.constant _) (PolyBound.pow (PolyBound.add small (PolyBound.constant _)) p.degree)
theorem log_affine {f:ℕ→ℕ} (poly:PolyBound f):∃C:ℕ,∀n,bits (f n)≤C*(n+1):=by
  obtain ⟨a,d,h⟩:=poly;refine ⟨a+d+2,?_⟩;intro n
  have grow:n+1≤2^(n+1):=Nat.lt_two_pow_self.le
  have upper:f n≤2^(a+d*(n+1)):=calc
    _≤a*(n+1)^d:=h n
    _≤2^a*(2^(n+1))^d:=Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left grow d)
    _=_:=by rw [←pow_mul,←pow_add,Nat.mul_comm (n+1) d]
  have lg:(f n).log2≤a+d*(n+1):=by
    rw [Nat.log2_eq_log_two];exact (Nat.log_mono_right (b:=2) upper).trans_eq (Nat.log_pow (by decide) _)
  unfold bits;nlinarith only [lg,Nat.zero_le (a*n),Nat.zero_le n]
def m (p:WilliamsHierarchy.Program) (A n:ℕ):ℕ:=witnessWidth p A n
def s (p:WilliamsHierarchy.Program) (A n:ℕ):ℕ:=next (m p A n)
def threshold (p:WilliamsHierarchy.Program) (A:ℕ) (S:Shape) (n:ℕ):ℕ:=
  let R:=S.rounds.at_ n;let D:=S.rootBound.at_ n;R*(R*D+1)^2*m p A n
def Q (p:WilliamsHierarchy.Program) (A:ℕ) (S:Shape) (n:ℕ):ℕ:=next (threshold p A S n)
def k (S:Shape):ℕ:=S.rounds.degree+1
def setup (p:WilliamsHierarchy.Program) (A:ℕ) (S:Shape) (u:Word):Setting:=
  ⟨u,s p A u.length,Q p A S u.length,(modulus _).1,(modulus _).1⟩
theorem history_linear (p:WilliamsHierarchy.Program) (A:ℕ):∃C:ℕ,∀n,m p A n≤C*(n+1):=by
  refine ⟨2*A+3+WilliamsTableau.lanes p,?_⟩;intro n
  change A*(n+1)+1+(A*(n+1)+2+WilliamsTableau.lanes p)≤_
  nlinarith only [Nat.zero_le ((WilliamsTableau.lanes p)*n),Nat.zero_le n]
theorem m_poly (p:WilliamsHierarchy.Program) (A:ℕ):PolyBound (m p A):=by
  obtain ⟨C,h⟩:=history_linear p A;exact ⟨C,1,fun n=>by simpa only [pow_one] using h n⟩
theorem s_quadratic (p:WilliamsHierarchy.Program) (A:ℕ):∃C:ℕ,∀n,s p A n≤C*(n+1)^2:=by
  obtain ⟨B,b⟩:=history_linear p A;refine ⟨2*(B+16)^2,?_⟩;intro n
  have fit:m p A n+16≤(B+16)*(n+1):=by nlinarith only [b n,Nat.zero_le n]
  exact (modulus _).2.2.trans ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left fit 2)).trans_eq (by rw [mul_pow,Nat.mul_assoc]))
theorem q_poly (p:WilliamsHierarchy.Program) (A:ℕ) (S:Shape):PolyBound (Q p A S):=by
  apply prime_poly
  unfold threshold
  have rounds:PolyBound S.rounds.at_:=⟨_,_,fun _=>le_rfl⟩
  have roots:PolyBound S.rootBound.at_:=⟨_,_,fun _=>le_rfl⟩
  repeat' first|exact rounds|exact roots|exact m_poly p A|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul
theorem design_room (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A) (S:Shape):∀ᶠn:ℕ in atTop,
    S.rounds.at_ n≤s p A n^k S:=by
  filter_upwards [eventually_ge_atTop S.rounds.coefficient] with n ho
  have lo:n+1≤m p A n:=by
    change n+1≤A*(n+1)+1+(A*(n+1)+2+WilliamsTableau.lanes p)
    have base:=Nat.le_mul_of_pos_left (n+1) pos;omega
  have big:n+1≤s p A n:=lo.trans (modulus _).2.1.le
  change S.rounds.coefficient*(n+1)^S.rounds.degree≤(s p A n)^(S.rounds.degree+1)
  rw [pow_succ'];exact Nat.mul_le_mul (ho.trans ((Nat.le_succ n).trans big)) (Nat.pow_le_pow_left big _)
end Paper7.WilliamsIKW.Rates
#print axioms Paper7.WilliamsIKW.Rates.q_poly
#print axioms Paper7.WilliamsIKW.Rates.design_room
