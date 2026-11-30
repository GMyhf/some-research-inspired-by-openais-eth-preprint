import Paper7.QuantumCircuitOutputs

/-! At an actually visited prefix, the next zero child is precisely
one of the original circuit's specified arbitrary-subset marginals.
This public query, the common denominator, and both signed numerator
coordinates drive the concrete finite-fair-word controller. -/
noncomputable section
namespace Paper7.QuantumOutputs
open QuantumFrontier (Basis)
open QuantumCircuit QuantumMarginal QuantumSampler QuantumSurd Filter Topology
open scoped Classical BigOperators
def boundary (s:List Bool) (n:ℕ):Basis n:=fun i=>s[i.val]?.getD false
def measured (s:List Bool) (n:ℕ):Finset (Fin n):=Finset.univ.filter (fun i=>i.val<s.length)
theorem bits_zero (b:Bool) (y:Bits n):bits (n+1) (b,y) 0=b:=rfl
theorem bits_next (b:Bool) (y:Bits n) (i:Fin n):bits (n+1) (b,y) i.succ=bits n y i:=rfl
theorem matching (n:ℕ) (s:List Bool) (y:Bits n) (bound:s.length≤n):
    agrees n s y=true ↔ allowed (measured s n) (boundary s n) (bits n y):=by
  induction n generalizing s with
  | zero=>have nil:s=[]:=List.length_eq_zero_iff.mp (by omega);subst s;simp [allowed,measured,agrees]
  | succ n ih=>
    cases s with
    | nil=>simp [agrees,allowed,measured]
    | cons b s=>
      rcases y with ⟨v,y⟩;have bound_:s.length≤n:=by simpa using bound
      change (b==v&&agrees n s y)=true ↔ _
      simp only [Bool.and_eq_true,beq_iff_eq,ih s y bound_]
      constructor
      · rintro ⟨rfl,h⟩ i
        refine Fin.cases ?_ (fun j=>?_) i
        · intro _;simp [bits_zero,boundary]
        · intro hit_;rw [bits_next];exact h j (by simpa [measured] using hit_)
      · intro h
        have first_:bits (n+1) (v,y) 0=boundary (b::s) (n+1) 0:=h 0 (by simp [measured])
        refine ⟨(by simpa [bits_zero,boundary] using first_.symm),?_⟩
        intro i hi
        have e:=h i.succ (by simpa [measured] using hi)
        simpa [bits_next,boundary] using e
theorem overrun (n:ℕ) (s:List Bool) (long_:n<s.length) (y:Bits n):agrees n s y=false:=by
  induction n generalizing s with
  | zero=>cases s <;>simp_all [agrees]
  | succ n ih=>cases s with
    | nil=>simp at long_
    | cons b s=>rcases y with ⟨v,y⟩;simp [agrees,ih s (by simpa using long_) y]
def query (gs:List (Gate n)) (x:Basis n) (s:List Bool):Pair:=
  if s.length≤n then two gs x (boundary s n) (measured s n) else ⟨0,0⟩
theorem original_query (gs:List (Gate n)) (x:Basis n) (s:List Bool):query gs x s=lookup (source gs x) s:=by
  apply pair_injective;rw [source,queried];unfold query
  by_cases bound:s.length≤n
  · rw [if_pos bound];have h:=(QuantumMarginal.original gs x (boundary s n) (measured s n)).2.2
    rw [eq_div_iff (by positivity:(2:ℝ)^denom gs≠0)] at h
    rw [←h,marginal,Finset.sum_mul,←Equiv.sum_comp (bits n)]
    apply Finset.sum_congr rfl;intro y _
    by_cases ok:agrees n s y=true
    · rw [if_pos ok,if_pos ((matching n s y bound).mp ok),coeff,mul_comm]
    · rw [if_neg ok,if_neg (fun e=>ok ((matching n s y bound).mpr e)),zero_mul]
  · simp [bound,overrun n s (by omega),QuantumSurd.value]
def actual (gs:List (Gate n)) (x:Basis n) (ws:Tapes n):Option (Bits n):=
  (reader (query gs x) n [] (initial gs) ws).2
theorem executed (gs:List (Gate n)) (x:Basis n) (ws:Tapes n):actual gs x ws=sample (source gs x) ws:=by
  apply observed _ _ [] _ (initial_root gs x)
  intro s;exact original_query gs x s
theorem output (gs:List (Gate n)) (x:Basis n) (y:Bits n):
    Tendsto (fun t=>(((arrays t n).filter (fun w=>decide (actual gs x w=some y))).length:ℝ)/(arrays t n).length)
      atTop (𝓝 (prob gs x (bits n y))):=by
  have pos:0<QuantumSurd.value (total (source gs x)):=by rw [orig_height];positivity
  have h:=QuantumSampler.original _ (positive_ gs x) pos y
  simp_rw [executed];change Tendsto (fun t=>(reports (source gs x) t y:ℝ)/(arrays t n).length) _ _
  rw [orig_height] at h
  have w:weight (source gs x) y=coefficient gs x y:=leaves _ _ _
  rw [w,coeff,mul_div_cancel_left₀ _ (by positivity)] at h;exact h
#print axioms original_query
#print axioms output
end Paper7.QuantumOutputs
end
