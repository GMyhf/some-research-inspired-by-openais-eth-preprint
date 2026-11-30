import Paper7.NormalBarrierQuotientBasisCost
import Paper7.NormalBarrierQuotientRecovery

/-! The score and quotient map used by recovery are computed from the
observed Boolean table using one fast Walsh transform and an explicit
pivot basis. No period space, hidden map or independent-rank promise
is supplied to these computations. -/

namespace Paper7.NormalBarrier.QuotientRecovery
open QuadraticVerifier TraceSlices LinearMap BinaryBasis
open scoped BigOperators

def indicator (h : X k → Bool) (x : X k) : ℤ := if h x then 1 else 0

def frequencies (h : X k → Bool) := FastWalsh.transform (FastWalsh.tabulate k (indicator h)).1

theorem frequency_value (h : X k → Bool) (v : X k) :
    FastWalsh.get (frequencies h).1 v=walshCoeff h (form (packed v)) := by
  rw [frequencies,(FastWalsh.transform_exact _).1]
  unfold FastWalsh.coefficient walshCoeff
  apply Finset.sum_congr rfl
  intro x _
  rw [(FastWalsh.reads k (indicator h)).1]
  change indicator h x*phase (dot v x)=(if h x then 1 else 0)*phase (dot (entry (packed v)) x)
  simp only [indicator,show entry (packed v)=v from funext (entry_packed v)]

def observed (h : X k → Bool) (order : Fin (Fintype.card (X k)) ≃ X k) : List (Row k) :=
  let data := (frequencies h).1
  ((List.ofFn order).filter (fun v => FastWalsh.get data v≠0)).map packed

theorem observed_ann (h : X k → Bool) (order : Fin (Fintype.card (X k)) ≃ X k) (x : X k) :
    (∀q∈observed h order,form q x=0) ↔ x∈periods h := by
  rw [period_coords]
  constructor
  · intro rows f hf
    have mem : packed (coeff f)∈observed h order := by
      refine List.mem_map.mpr ⟨coeff f,List.mem_filter.mpr ⟨List.mem_ofFn.mpr (order.surjective _),?_⟩,rfl⟩
      have nz := (Finset.mem_filter.mp hf).2
      simpa only [frequency_value,all_forms,decide_eq_true_eq] using nz
    exact (congrArg (fun p : Form k => p x) (all_forms f)).symm.trans (rows _ mem)
  · intro annih q mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    refine annih _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
    have nz := (List.mem_filter.mp hv).2
    simpa only [frequency_value,decide_eq_true_eq] using nz

def actualBasis (h : X k → Bool) (order : Fin (Fintype.card (X k)) ≃ X k) :=
  (buildWork (observed h order)).1

def actualMap (h : X k → Bool) (order : Fin (Fintype.card (X k)) ≃ X k) := matrix (actualBasis h order)

theorem actual_onto (h : X k → Bool) (order : Fin (Fintype.card (X k)) ≃ X k) :
    Function.Surjective (actualMap h order) := by
  apply matrix_onto
  rw [actualBasis,(buildWork_exact _).1]
  exact build_ordered _

theorem actual_kernel (h : X k → Bool) (order : Fin (Fintype.card (X k)) ≃ X k) :
    ker (actualMap h order)=periods h := by
  ext x
  have points : (actualMap h order) x=0 ↔ annihilates (actualBasis h order) x := by
    constructor
    · intro eq a ha
      obtain ⟨i,hi⟩ := List.get_of_mem ha
      subst a
      exact congrFun eq i
    · intro eq
      funext i
      exact eq _ (List.get_mem _ i)
  rw [mem_ker,points,actualBasis,(buildWork_exact _).1,build_ann,observed_ann]

theorem actual_dimension (h : X k → Bool) (order : Fin (Fintype.card (X k)) ≃ X k) :
    (actualBasis h order).length=dimension h := by
  have rk := (actualMap h order).finrank_range_add_finrank_ker
  have whole := (periods h).finrank_quotient_add_finrank (R:=F)
  rw [LinearMap.range_eq_top.mpr (actual_onto h order),finrank_top,Module.finrank_fin_fun,actual_kernel] at rk
  unfold dimension
  omega

theorem observed_length (h : X k → Bool) (order : Fin (Fintype.card (X k)) ≃ X k) :
    (observed h order).length≤2^k := by
  unfold observed
  simp only [List.length_map]
  exact (List.length_filter_le _ _).trans_eq (List.length_ofFn.trans (card_cube k))

/-- Point queries, butterfly additions/subtractions, and row payload bit
accesses of the three actual stages. -/
theorem stage_costs (h : X k → Bool) (order : Fin (Fintype.card (X k)) ≃ X k) :
    (FastWalsh.tabulate k (indicator h)).2=2^k ∧
    (frequencies h).2=k*2^k ∧
    (buildWork (observed h order)).2≤2^k*(k*(1+3*k)+k) :=
  ⟨(FastWalsh.reads ..).2,(FastWalsh.transform_exact _).2,
    (buildWork_exact _).2.trans (Nat.mul_le_mul_right _ (observed_length h order))⟩

end Paper7.NormalBarrier.QuotientRecovery

#print axioms Paper7.NormalBarrier.QuotientRecovery.actual_dimension
#print axioms Paper7.NormalBarrier.QuotientRecovery.stage_costs
