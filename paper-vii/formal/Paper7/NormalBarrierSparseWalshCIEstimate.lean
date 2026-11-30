import Paper7.NormalBarrierSparseWalshCIBitSearch
import Paper7.NormalBarrierSparseWalshCIRIP

/-! Put each estimated signed value at its decoded address only when
the address hashes back to the originating selected bin. An address
can then receive a single unambiguous update. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoding
open QuadraticVerifier Finset
open scoped BigOperators Classical
variable {I B : Type*} [Fintype I]

def put (h : I→B) (T : Finset B) (value : B→ℤ) (candidate : B→I) (i : I) :=
  if h i∈T ∧ candidate (h i)=i then value (h i) else 0

def estimate (h : X w→B) (T : Finset B) (x : X w→ℤ) := put h T (binsum h x) (guess h x)

theorem put_bound (h : I→B) (T : Finset B) (val : B→ℤ) (cand : B→I) (b : B) :
    localMass h (put h T val cand) b≤|val b| := by
  calc
    _≤∑i:I,(if cand b=i then |val b| else 0) := by
      apply sum_le_sum;intro i _
      by_cases e:h i=b <;> by_cases f:cand b=i <;> by_cases s:b∈T <;>
        simp [put,e,f,s]
    _=_ := by simp

omit [Fintype I] in
theorem put_zero (h : I→B) (T : Finset B) (val : B→ℤ) (cand : B→I) (b : B) (absent : b∉T)
    (i : I) (e:h i=b) : put h T val cand i=0 := by simp [put,e,absent]

theorem residual_local (h : I→B) (x y : I→ℤ) (b : B) :
    localMass h (fun i=>x i-y i) b≤localMass h x b+localMass h y b := by
  unfold localMass binsum;rw [←sum_add_distrib]
  apply sum_le_sum;intro i _
  by_cases e:h i=b
  · simpa only [if_pos e] using abs_sub (x i) (y i)
  · simp [e]

theorem correct_bin (h : I→B) (T : Finset B) (val : B→ℤ) (cand : B→I) (x : I→ℤ)
    (v : I) (selected : h v∈T) (hit : cand (h v)=v) :
    localMass h (fun i=>x i-put h T val cand i) (h v)=away h x v+|x v-val (h v)| := by
  let r:=fun i=>x i-put h T val cand i
  have away_ : away h r v=away h x v := by
    apply sum_congr rfl
    intro i hi
    have ne : v≠i := (mem_erase.mp hi).1.symm
    by_cases e:h i=h v
    · simp [r,put,e,hit,ne]
    · simp [e]
  have exact_:r v=x v-val (h v):=by simp [r,put,selected,hit]
  exact (rest_mass h r v).symm.trans (by rw [away_,exact_])

theorem outside_mass (h : I→B) (T : Finset B) (val : B→ℤ) (cand : B→I) (x : I→ℤ)
    (b : B) (off : b∉T) :
    localMass h (fun i=>x i-put h T val cand i) b=localMass h x b := by
  apply sum_congr rfl;intro i _
  by_cases e:h i=b
  · simp [e,put_zero h T val cand b off i e]
  · simp [e]

theorem support_estimate (h : I→B) (T : Finset B) (val : B→ℤ) (cand : B→I) :
    (univ.filter (fun i=>put h T val cand i≠0)).card≤T.card := by
  apply Nat.le_trans (Finset.card_le_card (t:=T.image cand) ?_) (Finset.card_image_le)
  intro i inside
  have nz:put h T val cand i≠0:=(mem_filter.mp inside).2
  by_cases active:h i∈T ∧ cand (h i)=i
  · exact mem_image.mpr ⟨h i,active.1,active.2⟩
  · exact (nz (if_neg active)).elim

end Paper7.NormalBarrier.SparseWalshCI.Decoding
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.correct_bin
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.support_estimate
