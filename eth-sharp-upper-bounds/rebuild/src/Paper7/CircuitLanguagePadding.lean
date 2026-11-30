import Paper7.CircuitLanguageRoot
import Paper7.CircuitSparseResidues

/-! The fixed-density threshold uses an explicitly computable
zero-padding map on arbitrary binary source inputs. At each output
length the possible images are controlled by one original length. -/

namespace Paper7.CircuitLanguages.Padding
open Fields ReductionLanguages

def height (k m : ℕ) := (m+2)^(k+1)

theorem width_le_height (k m : ℕ) : m≤height k m := by
  have one : m+2≤(m+2)^(k+1) := by simpa using Nat.pow_le_pow_right (by omega : 0<m+2) (by omega : 1≤k+1)
  exact (Nat.le_add_right _ _).trans one

theorem finds (k m : ℕ) : root k (height k m)=m+2 := by
  have f := minima k (height k m)
  refine Nat.le_antisymm (f.2 (m+2) le_rfl) ?_
  by_contra! tooSmall
  exact (Nat.not_lt_of_ge f.1) (Nat.pow_lt_pow_left tooSmall (Nat.succ_ne_zero k))

def originalLength (k n : ℕ) := root k n-2

def extend (x : Fin m→Bool) (N : ℕ) (j : Fin N) : Bool := if h:j.val<m then x ⟨j.val,h⟩ else false

def put (k : ℕ) (x : Input) : Input := ⟨height k x.1,extend x.2 _⟩

theorem low_le (k n : ℕ) : originalLength k n≤n := by
  have start := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem (roots k n) (nonempty k n))).1
  change root k n<n+1 at start
  unfold originalLength
  omega

def firstBits (k : ℕ) (x : Input) : Fin (originalLength k x.1)→Bool :=
  fun i => x.2 ⟨i.val,i.isLt.trans_le (low_le k x.1)⟩

def get (k : ℕ) (x : Input) : Option Input :=
  let m := originalLength k x.1
  if x.1=height k m ∧ x.2=extend (firstBits k x) x.1 then some ⟨m,firstBits k x⟩ else none

theorem length_put (k : ℕ) (x : Input) : originalLength k (put k x).1=x.1 := by
  simp [put,originalLength,finds]

theorem roundtrip (k : ℕ) (x : Input) : get k (put k x)=some x := by
  obtain ⟨m,x⟩ := x
  have e : originalLength k (height k m)=m := by simp [originalLength,finds]
  have pr : (⟨originalLength k (height k m),firstBits k (put k ⟨m,x⟩)⟩ : Input)=⟨m,x⟩ := by
    apply Fin.sigma_eq_of_eq_comp_cast e
    funext j
    have lt : j.val<m := j.isLt.trans_eq e
    simp [firstBits,put,extend,lt]
    exact congrArg x (Fin.ext rfl)
  have matchAll : extend (firstBits k (put k ⟨m,x⟩)) (height k m)=extend x (height k m) :=
    congrArg (fun t : Input => extend t.2 (height k m)) pr
  unfold get
  change (if height k m=height k (originalLength k (height k m)) ∧ extend x (height k m)=_ then _ else _)=_
  rw [if_pos ⟨congrArg (height k) e.symm,matchAll.symm⟩]
  exact congrArg some pr

def language (k : ℕ) (L : Language) (x : Input) := ∃v,get k x=some v ∧ L v

theorem source_iff (k : ℕ) (L : Language) (x : Input) : language k L (put k x) ↔ L x := by
  simp [language,roundtrip]

theorem slice_count (k N : ℕ) (L : Language) : (Sparse.slice (language k L) N).card≤2^(originalLength k N) := by
  classical
  let f (x : Fin (originalLength k N)→Bool) := extend x N
  have sub : Sparse.slice (language k L) N⊆Finset.univ.image f := by
    intro x mem
    have yes : language k L ⟨N,x⟩ := (Finset.mem_filter.mp mem).2
    obtain ⟨v,p,_⟩ := yes
    unfold get at p
    dsimp only at p
    split at p
    · next h => exact Finset.mem_image.mpr ⟨firstBits k ⟨N,x⟩,Finset.mem_univ _,h.2.symm⟩
    · contradiction
  exact (Finset.card_le_card sub).trans (by simpa using Finset.card_image_le (s:=Finset.univ) (f:=f))

theorem description_density (k N : ℕ) (L : Language) :
    ((Sparse.slice (language k L) N).card:ℝ)≤(2:ℝ)^((N:ℝ)^(((k+1:ℕ):ℝ)⁻¹)) := by
  have base := root_upper k N
  have short : (originalLength k N:ℝ)≤(N:ℝ)^(((k+1:ℕ):ℝ)⁻¹) := by
    by_cases two : 2≤root k N
    · rw [originalLength,Nat.cast_sub two]
      push_cast at base ⊢
      linarith
    · have z : originalLength k N=0 := by unfold originalLength; omega
      rw [z,Nat.cast_zero]
      positivity
  calc
    _ ≤ ((2^(originalLength k N):ℕ):ℝ) := by exact_mod_cast slice_count k N L
    _ = (2:ℝ)^((originalLength k N:ℕ):ℝ) := by simp
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) short

end Paper7.CircuitLanguages.Padding
#print axioms Paper7.CircuitLanguages.Padding.source_iff
#print axioms Paper7.CircuitLanguages.Padding.description_density
