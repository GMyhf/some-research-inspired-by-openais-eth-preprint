import Paper7.NormalBarrierQuotientSpectralBit
import Paper7.NormalBarrierQuotientPivotRows

/-! The ascending physical address scan builds a surjective matrix
whose kernel is exactly the periods of the actual sampled truth table. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Gaussian
open QuadraticVerifier QuadraticVerifier.RankReduction.Physical.Walsh BinaryBasis TraceSlices
open scoped Classical

def frequency (k j : ℕ) := packed (Coordinates.big k j)
def on (h : X k→Bool) (j : ℕ) := PeriodTest.support h (Coordinates.big k j)
def accumulated (h : X k→Bool) : ℕ→List (Item k)
  | 0=>[]
  | j+1=>if on h j then insertRow (frequency k j) (accumulated h j) else accumulated h j
def basis_ (h : X k→Bool) := accumulated h (2^k)
def mapping (h : X k→Bool) := matrix (basis_ h)

theorem ordered (h : X k→Bool) (j : ℕ) : Ordered (accumulated h j) := by
  induction j with
  | zero=>exact .nil
  | succ j ih=>unfold accumulated;split
               · exact insert_ordered _ ih _
               · exact ih

theorem small (h : X k→Bool) (j : ℕ) : (accumulated h j).length≤k := length_le _ (ordered h j)

theorem prefix_ (h : X k→Bool) (x : X k) (j : ℕ) : annihilates (accumulated h j) x ↔
    ∀ i, i<j → on h i=true → form (frequency k i) x=0 := by
  induction j with
  | zero=>simp only [accumulated,ann_nil,Nat.not_lt_zero,false_implies,implies_true]
  | succ j ih=>
    have part : (∀ i, i<j+1 → on h i=true → form (frequency k i) x=0) ↔
        (on h j=true → form (frequency k j) x=0) ∧ ∀i, i<j → on h i=true → form (frequency k i) x=0 := by
      constructor
      · intro all_;exact ⟨all_ j (Nat.lt_succ_self _),fun i hi=>all_ i (Nat.lt_succ_of_lt hi)⟩
      · rintro ⟨last_,rest⟩ i hi;by_cases eq_:i=j
        · exact eq_ ▸ last_
        · exact rest i (by omega)
    rw [part,accumulated];cases eq_:on h j <;>simp [insert_ann,ih]

theorem full (h : X k→Bool) (x : X k) : annihilates (basis_ h) x ↔ x∈periods h := by
  rw [basis_,prefix_,period_coords]
  let all_ := (enumerate k).trans (Coordinates.reverse_ k).toEquiv
  constructor
  · intro kill f hf
    obtain ⟨i,hi⟩ := all_.surjective (coeff f)
    change Coordinates.big k i.val=coeff f at hi
    have nz : on h i.val=true := by rw [on,hi,PeriodTest.support,decide_eq_true_eq,PeriodTest.spectrum_value,all_forms];exact (Finset.mem_filter.mp hf).2
    have matched:=kill i.val i.isLt nz
    simpa only [frequency,hi,all_forms] using matched
  · intro kill i _ live
    apply kill _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
    simpa only [on,PeriodTest.support,decide_eq_true_eq,PeriodTest.spectrum_value,frequency] using live

theorem onto (h : X k→Bool) : Function.Surjective (mapping h) := matrix_onto _ (ordered h _)
theorem kernel (h : X k→Bool) : LinearMap.ker (mapping h)=periods h := by
  ext x
  have coords : mapping h x=0 ↔ annihilates (basis_ h) x := by
    constructor
    · intro zero a mem
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
      exact congrFun zero ⟨j,hj⟩
    · intro ann_;funext j;exact ann_ _ (List.get_mem _ j)
  rw [LinearMap.mem_ker,coords,full]
theorem dimension_ (h : X k→Bool) : (basis_ h).length=dimension h := by
  have rk:=(mapping h).finrank_range_add_finrank_ker
  have whole:=(periods h).finrank_quotient_add_finrank (R:=F)
  rw [LinearMap.range_eq_top.mpr (onto h),finrank_top,Module.finrank_fin_fun,kernel] at rk
  unfold dimension;omega

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Gaussian
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Gaussian.dimension_
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Gaussian.kernel

