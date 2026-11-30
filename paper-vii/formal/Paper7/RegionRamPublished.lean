import Paper7.RegionRamD4bOriginal
/-! The displayed D4b bounds for a nonempty diagram, charging both
ordinary working tapes and addressed storage. The two public address
fields grow logarithmically in the original source length. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Ram
open NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

theorem compact_addresses:∃A b:ℕ,∀(q:Demand.Query) (j:ℕ),
    (byte q.x.limit q.v j q.pins).length≤1+2*(A+b*q.x.limit.size)+(q.x.region q.v).ports:=by
  obtain ⟨C,b,budget⟩:=bound_polynomial
  refine ⟨C.size,b,?_⟩;intro q j
  let U:=q.x.limit
  have cap:(U+1)^b≤(2^U.size)^b:=Nat.pow_le_pow_left (Nat.lt_size_self U) b
  have strict:C*(U+1)^b<2^C.size*(2^U.size)^b:=
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self C) (Nat.pow_pos (Nat.succ_pos U))).trans_le (Nat.mul_le_mul_left _ cap)
  rw [←pow_mul,←pow_add,Nat.mul_comm U.size b] at strict
  have compressed:(bound U).size≤C.size+b*U.size:=Nat.size_le.mpr ((budget U).trans_lt strict)
  rw [←coordinates,Tables.address_len];change 1+2*(bound U).size+(q.x.region q.v).ports≤1+2*(C.size+b*U.size)+(q.x.region q.v).ports
  omega

theorem d4b_nonempty (D:Decider) (d:Fin D.k) (a:ℕ):∃z:Program,∃A e K:ℕ,
    ∀(x:Source) (f:x.Values) (M J W:ℕ) (T h:ℕ→ℕ),0<x.rows.length→
    x.Ground f D d M J W T→Demand.Limits x a M J W T h→let P:=A*(x.limit+1)^e
    ∃t:ℕ,∃m:Tables.Memory,
      (t:ℝ)≤(P:ℝ)*(∑v∈Finset.range x.rows.length,(2:ℝ)^
        (((x.region v).ports:ℝ)+(h v:ℝ)+(K:ℝ)*(x.region v).cost)) ∧
      Runs z x.original (cells x) P m t ∧ Complete x f m ∧
      P+cells x≤P*(1+∑v∈Finset.range x.rows.length,2^(x.region v).ports) ∧
      ∀k:Word,cells x<2^k.length→m k=false:=by
  obtain ⟨z,A,e,K,run_⟩:=d4b D d a
  refine ⟨z,A,e,K,?_⟩;intro x f M J W T h live ground limits
  obtain ⟨t,m,clock,actual,correct,area,outside⟩:=run_ x f M J W T h ground limits
  rw [max_eq_right (x.tariff_one (Nat.cast_nonneg K) h live)] at clock
  let P:=A*(x.limit+1)^e;let s:=∑v∈Finset.range x.rows.length,2^(x.region v).ports
  have sum_:s=x.total:=(x.offset_sum x.rows.length).symm
  have count:1≤s:=sum_.symm ▸ (live.trans_le (x.offset_le x.rows.length))
  change cells x≤P*max 1 s at area
  rw [max_eq_right count] at area
  exact ⟨t,m,clock,actual,correct,by change P+cells x≤P*(1+s);rw [Nat.mul_add,Nat.mul_one];exact Nat.add_le_add_left area P,outside⟩

end Paper7.RegionHierarchy.Deployment.Ram
#print axioms Paper7.RegionHierarchy.Deployment.Ram.compact_addresses
#print axioms Paper7.RegionHierarchy.Deployment.Ram.d4b_nonempty
