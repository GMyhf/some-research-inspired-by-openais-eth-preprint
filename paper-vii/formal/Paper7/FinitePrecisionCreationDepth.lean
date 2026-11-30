import Paper7.FinitePrecisionCreationLocal
import Paper7.FinitePrecisionTradeoff

/-! The exact N10 maximum local depth and both optimal prices for any
specified positive number of parallel division phases. -/

namespace Paper7.CreationPrice

open FinitePrecision CanonicalLift Finset
open scoped Classical
noncomputable section

def admitted (t p : ℕ) : Finset ℕ := (range (t+1)).filter (fun z=>factOrder (2^z-1)≤p)

theorem admitted_nonempty (t p : ℕ) : (admitted t p).Nonempty := by
  refine ⟨0,?_⟩
  simp [admitted,factOrder]

def remaining (t p : ℕ) : ℕ := (admitted t p).max' (admitted_nonempty t p)

theorem remaining_spec (t p : ℕ) : remaining t p≤t ∧ factOrder (2^remaining t p-1)≤p := by
  have mem:=Finset.max'_mem (admitted t p) (admitted_nonempty t p)
  change remaining t p∈admitted t p at mem
  simp only [admitted,mem_filter,mem_range] at mem
  exact ⟨by omega,mem.2⟩

theorem remaining_iff (t p z : ℕ) (bound : z≤t) :
    factOrder (2^z-1)≤p ↔ z≤remaining t p := by
  constructor
  · intro enough
    exact Finset.le_max' (admitted t p) z (by simp only [admitted,mem_filter,mem_range];exact ⟨by omega,enough⟩)
  · intro small
    exact (factOrder_mono (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by decide : 1≤2) small) 1)).trans (remaining_spec t p).2

def localDepth (t b : ℕ) : ℕ := t-remaining t (creation t b)

theorem printed_depth (t b : ℕ) :
    localDepth t b=t-((range (t+1)).filter (fun z=>2^z-1-z≤creation t b)).max'
      (by refine ⟨0,?_⟩;simp) := by
  simp only [localDepth,remaining,admitted,factorial_before_power]

theorem column_local_iff (t b u : ℕ) (positive : 1≤t) :
    Local u (creation t b+1)
      (fun x=>(table t b (columnOne t positive) x : Word (creation t b+1))) ↔ localDepth t b≤u := by
  have largest:=(remaining_spec t (creation t b)).1
  by_cases depth : u≤t
  · constructor
    · intro h
      have enough:=local_lower t b u positive depth h
      have remain:=(remaining_iff t (creation t b) (t-u) (by omega)).mp enough
      unfold localDepth;omega
    · intro h
      have remain : t-u≤remaining t (creation t b) := by unfold localDepth at h;omega
      exact local_upper t b u depth ((remaining_iff t (creation t b) (t-u) (by omega)).mpr remain) _
  · constructor
    · intro _;unfold localDepth;omega
    · intro _
      exact local_mono (local_upper t b t le_rfl (by simp [factOrder]) (columnOne t positive)) (by omega)

theorem full_local_iff (t b u : ℕ) (positive : 1≤t) :
    (∀j : Fin (q t),Local u (creation t b+1) (fun x=>(table t b j x : Word (creation t b+1)))) ↔
      localDepth t b≤u := by
  constructor
  · intro h;exact (column_local_iff t b u positive).mp (h (columnOne t positive))
  · intro h j
    by_cases depth : u≤t
    · have remain : t-u≤remaining t (creation t b) := by
        have largest:=(remaining_spec t (creation t b)).1
        unfold localDepth at h
        omega
      exact local_upper t b u depth ((remaining_iff t (creation t b) (t-u) (by omega)).mpr remain) j
    · exact local_mono (local_upper t b t le_rfl (by simp [factOrder]) j) (by omega)

theorem column_depth (t b : ℕ) (positive : 1≤t) :
    precisionDepth (creation t b+1)
      (fun x=>(table t b (columnOne t positive) x : Word (creation t b+1)))=localDepth t b := by
  apply Nat.le_antisymm
  · exact (precisionDepth_le_iff _ _ _).mpr ((column_local_iff t b _ positive).mpr le_rfl)
  · exact (column_local_iff t b _ positive).mp ((precisionDepth_le_iff _ _ _).mp le_rfl)

theorem phase_exact (t b : ℕ) (positive : 1≤t) (caps : List ℕ) :
    (∀j : Fin (q t),Staged (fun _ : Unit=>q t) caps (creation t b+1)
      (fun x=>(table t b j x : Word (creation t b+1)))) ↔ localDepth t b≤depthOfSchedule caps := by
  rw [←full_local_iff t b _ positive]
  exact forall_congr' (fun j=>staged_iff_local caps _ _)

theorem phase_prices (t b d : ℕ) (positive : 1≤t) (phases : 0<d) :
    let s:=localDepth t b/d
    let r:=localDepth t b%d
    (∀j : Fin (q t),Staged (fun _ : Unit=>q t) (balancedCaps d s r) (creation t b+1)
      (fun x=>(table t b j x : Word (creation t b+1)))) ∧
    (balancedCaps d s r).length=d ∧ (balancedCaps d s r).sum=optimalLoss d s r ∧
    capPeak (balancedCaps d s r)=optimalPeak s r ∧
    ∀caps,caps.length≤d → (∀j : Fin (q t),Staged (fun _ : Unit=>q t) caps (creation t b+1)
      (fun x=>(table t b j x : Word (creation t b+1)))) →
      optimalLoss d s r≤caps.sum ∧ optimalPeak s r≤capPeak caps := by
  dsimp only
  have sharp:=sharp_phase_prices phases (creation t b+1)
    (fun x=>(table t b (columnOne t positive) x : Word (creation t b+1)))
  dsimp only at sharp
  rw [column_depth] at sharp
  obtain ⟨build,length,sum,peak,lower⟩:=sharp
  refine ⟨?_,length,sum,peak,fun caps length all=>lower caps length (all (columnOne t positive))⟩
  apply (phase_exact t b positive _).mpr
  have depth := (staged_iff_depth_le _ _ _).mp build
  simpa only [column_depth] using depth

#print axioms printed_depth
#print axioms column_depth
#print axioms phase_exact
#print axioms phase_prices

end
end Paper7.CreationPrice
