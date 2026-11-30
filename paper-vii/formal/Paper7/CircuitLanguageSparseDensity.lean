import Paper7.CircuitLanguageSparseExceptions
import Paper7.CircuitLanguageBudgets

/-! Translate the source bound on the logarithm of the YES slice to
the exact integer prime quota. A YES word satisfies every emitted
query at every length, independent of the size of its slice. -/
namespace Paper7.CircuitLanguages.Preparation.SparseDensity
open ReductionLanguages Filter
def Small (L : Language) := ∀η : ℝ,0<η→∀ᶠn : ℕ in atTop,
  Real.logb 2 (((Sparse.slice L n).card:ℝ)+1)≤(n:ℝ)^η

theorem eventually_few (L : Language) (small : Small L) (k : ℕ) :
    ∀ᶠn : ℕ in atTop,(Sparse.slice L n).card≤2^(Fields.root k n) := by
  let η:=(((k+1:ℕ):ℝ))⁻¹
  have positive : 0<η:=by dsimp [η];positivity
  filter_upwards [small η positive] with n le
  let c:=(Sparse.slice L n).card
  have real_ : (c:ℝ)+1≤(2:ℝ)^((n:ℝ)^η):=(Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp le
  have nearest : (n:ℝ)^η≤(Fields.root k n:ℝ):=by rw [Fields.root_exact];exact Nat.le_ceil _
  have power:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) nearest
  rw [Real.rpow_natCast] at power
  exact_mod_cast (show (c:ℝ)≤(2:ℝ)^(Fields.root k n) from by linarith)

theorem accepts_all (x : Input) (L : Language) (k : ℕ) (yes : L x) :
    ∀q∈Sparse.questions x.2 (Fields.root k x.1),Sparse.queryLanguage L (k+1) (Fields.word q) := by
  let n:=x.1
  let d:=Fields.root k n
  intro q mem
  obtain ⟨p,h,rfl⟩:=List.mem_map.mp mem
  have prime:=((Sparse.exact_list (Sparse.quantity n d)).2.2 p h).1
  refine ⟨_,by rw [Fields.bits_word,Sparse.Question.roundtrip],(Fields.minima k n).1,prime.one_lt,⟨x.2,yes,?_⟩⟩
  simpa only [Nat.zero_mul,Nat.zero_add] using (Sparse.scan_value p prime.pos x.1 x.2 0 prime.pos).symm

theorem no_empty (L : Language) (k : ℕ) : ¬Sparse.queryLanguage L k (Fields.word []) := by
  rintro ⟨q,h,_⟩;rw [Fields.bits_word] at h;cases h
end Paper7.CircuitLanguages.Preparation.SparseDensity
#print axioms Paper7.CircuitLanguages.Preparation.SparseDensity.eventually_few
