import Paper7.NormalBarrierSamplingEncoding
import Mathlib.Analysis.SpecificLimits.Normed

/-! Count the actual finite prefixes consumed by exact rejection.
There is one all-zero prefix of every length, and one first-hit prefix
of each length for each nonzero output. Their fair masses normalize
to one; the exact expected number of e-bit draws is q/(q−1). -/
noncomputable section
namespace Paper7.NormalBarrier.Sampling.Rejection
open scoped BigOperators Topology Classical
open Filter
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def terminal : (n : ℕ)→K→(Fin (n+1)→K)
  | 0,a=>fun _=>a
  | n+1,a=>Fin.cons 0 (terminal n a)

omit [Fintype K] in
theorem terminal_first (n : ℕ) {a : K} (nz : a≠0) : first (terminal n a)=some a := by
  induction n with
  | zero=>simp [terminal,first,nz]
  | succ n ih=>simpa [terminal,first] using ih

omit [Fintype K] [DecidableEq K] in
theorem terminal_last (n : ℕ) (a : K) : terminal n a (Fin.last n)=a := by
  induction n with
  | zero=>rfl
  | succ n ih=>change terminal n a (Fin.last n)=a;exact ih

omit [Fintype K] [DecidableEq K] in
theorem terminal_before (n : ℕ) (a : K) (i : Fin n) : terminal n a i.castSucc=0 := by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · exact ih j

def stopped (n : ℕ) : Finset (Fin (n+1)→K) :=
  (Finset.univ.erase (0:K)).image (terminal n)

theorem stopped_iff (n : ℕ) (x : Fin (n+1)→K) :
    x∈stopped n ↔ (∀i : Fin n,x i.castSucc=0) ∧ x (Fin.last n)≠0 := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
    exact ⟨terminal_before n a,by simpa only [terminal_last] using (Finset.mem_erase.mp ha).1⟩
  · rintro ⟨before,last⟩
    refine Finset.mem_image.mpr ⟨x (Fin.last n),Finset.mem_erase.mpr ⟨last,Finset.mem_univ _⟩,?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · exact terminal_last n _
    · rw [terminal_before,before]

theorem stopped_count (n : ℕ) : (stopped (K:=K) n).card=Fintype.card K-1 := by
  rw [stopped,Finset.card_image_of_injective]
  · simp
  · intro a b eq
    exact (terminal_last n a).symm.trans ((congrFun eq (Fin.last n)).trans (terminal_last n b))

def tail (n : ℕ) : ℝ :=
  ((Finset.univ.filter (fun x : Fin n→K=>first x=none)).card:ℝ)/Fintype.card (Fin n→K)
def mass (n : ℕ) : ℝ := ((stopped (K:=K) n).card:ℝ)/Fintype.card (Fin (n+1)→K)
def outputMass (n : ℕ) : ℝ := 1/(Fintype.card K:ℝ)^(n+1)

theorem tail_exact (n : ℕ) : tail (K:=K) n=((Fintype.card K:ℝ)⁻¹)^n := by
  rw [tail,failure_tapes]
  simp [div_eq_mul_inv]

theorem geometric_mean {x : ℝ} (nonnegative : 0≤x) (small : x<1) :
    HasSum (fun n : ℕ=>(n+1:ℝ)*(1-x)*x^n) (1-x)⁻¹ := by
  have norm : ‖x‖<1:=by simpa only [Real.norm_eq_abs,abs_of_nonneg nonnegative] using small
  have a:=hasSum_coe_mul_geometric_of_norm_lt_one norm
  have b:=hasSum_geometric_of_lt_one nonnegative small
  have nz:1-x≠0:=by linarith
  convert (a.add b).mul_left (1-x) using 1
  · funext n;ring
  · field_simp;ring

omit [DecidableEq K] in
theorem inverse_room : 0≤(Fintype.card K:ℝ)⁻¹ ∧ (Fintype.card K:ℝ)⁻¹≤1/2 := by
  have q:2≤Fintype.card K:=Fintype.one_lt_card
  have realq:(2:ℝ)≤Fintype.card K:=by exact_mod_cast q
  have pos:(0:ℝ)<Fintype.card K:=by exact_mod_cast Fintype.card_pos
  refine ⟨inv_nonneg.mpr pos.le,?_⟩
  have inv : (Fintype.card K:ℝ)⁻¹≤(2:ℝ)⁻¹ :=
    (inv_le_inv₀ pos (by norm_num : (0:ℝ)<2)).mpr realq
  simpa using inv

theorem mass_exact (n : ℕ) : mass (K:=K) n=
    (1-(Fintype.card K:ℝ)⁻¹)*((Fintype.card K:ℝ)⁻¹)^n := by
  have q:1≤Fintype.card K:=Nat.succ_le_of_lt Fintype.card_pos
  have pos:(Fintype.card K:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
  rw [mass,stopped_count,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_sub q,Nat.cast_one]
  rw [pow_succ]
  rw [inv_pow]
  field_simp

theorem normalized : HasSum (mass (K:=K)) 1 := by
  obtain ⟨low,half⟩:=inverse_room (K:=K)
  have small:(Fintype.card K:ℝ)⁻¹<1:=lt_of_le_of_lt half (by norm_num)
  have nz:1-(Fintype.card K:ℝ)⁻¹≠0:=by linarith
  have h:=(hasSum_geometric_of_lt_one low small).mul_left (1-(Fintype.card K:ℝ)⁻¹)
  change HasSum (fun n=>mass (K:=K) n) 1
  simp_rw [mass_exact]
  simpa only [mul_inv_cancel₀ nz] using h

theorem vanishing_tail : Tendsto (tail (K:=K)) atTop (𝓝 0) := by
  obtain ⟨low,half⟩:=inverse_room (K:=K)
  change Tendsto (fun n=>tail (K:=K) n) atTop (𝓝 0)
  simp_rw [tail_exact]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one low
    (lt_of_le_of_lt half (by norm_num : (1:ℝ)/2<1))

theorem mean_draws : HasSum (fun n : ℕ=>(n+1:ℝ)*mass (K:=K) n)
    (1-(Fintype.card K:ℝ)⁻¹)⁻¹ := by
  obtain ⟨low,half⟩:=inverse_room (K:=K)
  simpa only [mass_exact,mul_assoc] using geometric_mean low
    (lt_of_le_of_lt half (by norm_num : (1:ℝ)/2<1))

omit [DecidableEq K] in
theorem fair_nonzero : HasSum (outputMass (K:=K)) ((Fintype.card K:ℝ)-1)⁻¹ := by
  obtain ⟨low,half⟩:=inverse_room (K:=K)
  have small:(Fintype.card K:ℝ)⁻¹<1:=lt_of_le_of_lt half (by norm_num)
  have q:(Fintype.card K:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
  have h:=(hasSum_geometric_of_lt_one low small).mul_left (Fintype.card K:ℝ)⁻¹
  convert h using 1
  · funext n;simp [outputMass,pow_succ,div_eq_mul_inv]
  · field_simp

def expectedBits (w e : ℕ) : ℝ :=
  (w:ℝ)*e*∑'n : ℕ,(n+1:ℝ)*mass (K:=K) n

theorem exact_bits (w e : ℕ) : expectedBits (K:=K) w e=
    (w:ℝ)*e*(1-(Fintype.card K:ℝ)⁻¹)⁻¹ := by
  rw [expectedBits,mean_draws.tsum_eq]

theorem expected_bits (w e : ℕ) : expectedBits (K:=K) w e≤2*w*e := by
  obtain ⟨_,half⟩:=inverse_room (K:=K)
  have cap:(1-(Fintype.card K:ℝ)⁻¹)⁻¹≤2 := by
    have h:(1:ℝ)/2≤1-(Fintype.card K:ℝ)⁻¹:=by linarith
    have pos:(0:ℝ)<1-(Fintype.card K:ℝ)⁻¹:=by linarith
    have inv: (1-(Fintype.card K:ℝ)⁻¹)⁻¹≤((1:ℝ)/2)⁻¹ :=
      (inv_le_inv₀ pos (by norm_num : (0:ℝ)<1/2)).mpr h
    norm_num at inv;exact inv
  rw [exact_bits]
  calc
    _ ≤(w:ℝ)*e*2:=mul_le_mul_of_nonneg_left cap (by positivity)
    _ =_:=by ring

end Paper7.NormalBarrier.Sampling.Rejection
#print axioms Paper7.NormalBarrier.Sampling.Rejection.normalized
#print axioms Paper7.NormalBarrier.Sampling.Rejection.fair_nonzero
#print axioms Paper7.NormalBarrier.Sampling.Rejection.expected_bits
