import Paper7.NormalBarrierDual

/-! Uniform full-field seeds and a uniform binary readout. Exact finite
cardinality gives at least one-quarter success and a strict majority
after three independent one-sided trials. -/

noncomputable section
namespace Paper7.NormalBarrier.StatePath
open scoped BigOperators
open Module Fingerprint
variable {E S K:Type*} [Fintype E] [Fintype S] [DecidableEq S] [Field K] [Algebra Bit K]
  [Fintype K] [DecidableEq K] [CharP K 2] {w e:ℕ}

def successful (H:Host E S w) := Finset.univ.filter (fun z:Fin w→K => contract H z≠0)

omit [Algebra Bit K] in
theorem half_fields (H:Host E S w) (W:Finset (Finset (Fin w))) (yes:W.Nonempty)
    (odd:∀A∈W,Odd (extensions H A).card) (no:∀A∉W,(extensions H A).card=0)
    (space:2*w≤Fintype.card K) : (Fintype.card K)^w≤2*(successful (K := K) H).card := by
  let U := (Finset.univ:Finset K)
  have count := failure_rate H W yes odd no U
  have kpos : 0<(U.card:ℚ≥0) := by exact_mod_cast Fintype.card_pos
  have frac : (w:ℚ≥0)/U.card≤1/2 := by
    rw [div_le_div_iff₀ kpos (by norm_num)]
    simpa [U,mul_comm] using (show (2:ℚ≥0)*w≤Fintype.card K by exact_mod_cast space)
  have r := (div_le_div_iff₀ (pow_pos kpos w) (by norm_num : (0:ℚ≥0)<2)).mp (count.trans frac)
  have bound : 2*(bad H U).card≤U.card^w := by exact_mod_cast (by simpa [mul_comm] using r : (2:ℚ≥0)*(bad H U).card≤(U.card:ℚ≥0)^w)
  have all := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ) (fun z:Fin w→K => contract H z=0)
  have cells : bad H U=Finset.univ.filter (fun z:Fin w→K => contract H z=0) := by simp [bad,U]
  rw [←cells] at all
  change (bad H U).card+(successful H).card=(Finset.univ:Finset (Fin w→K)).card at all
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin] at all
  change 2*(bad H U).card≤(Fintype.card K)^w at bound
  omega

def trials (H:Host E S w) (B:Basis (Fin e) Bit K) :=
  Finset.univ.filter (fun pair:(Fin w→K)×(Fin e→Bit) => dual B pair.2 (contract H pair.1)≠0)

omit [CharP K 2] in
theorem trial_tally (H:Host E S w) (B:Basis (Fin e) Bit K) :
    2*(trials H B).card=2^e*(successful (K := K) H).card := by
  have eq : (trials H B).card=∑z:Fin w→K,(detected B (contract H z)).card := by
    unfold trials
    rw [Finset.card_filter,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro z _
    exact (Finset.card_filter _ _).symm
  rw [eq,Finset.mul_sum]
  calc
    _ = ∑z:Fin w→K,if contract H z≠0 then 2^e else 0 := by
      apply Finset.sum_congr rfl; intro z _
      by_cases hit:contract H z≠0
      · simpa [hit] using half_duals B hit
      · simp [not_ne_iff.mp hit,detected]
    _ = _ := by
      rw [←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,mul_comm]; rfl

theorem quarter (H:Host E S w) (B:Basis (Fin e) Bit K) (W:Finset (Finset (Fin w))) (yes:W.Nonempty)
    (odd:∀A∈W,Odd (extensions H A).card) (no:∀A∉W,(extensions H A).card=0) (space:2*w≤Fintype.card K) :
    Fintype.card ((Fin w→K)×(Fin e→Bit))≤4*(trials H B).card := by
  have twice := trial_tally H B
  have outer := half_fields H W yes odd no space
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  calc
    _ ≤ (2*(successful H).card)*2^e := Nat.mul_le_mul_right _ outer
    _ = 2*(2^e*(successful H).card) := by ring
    _ = _ := by rw [←twice]; ring

theorem three_trials {A:Type*} [Fintype A] (miss:Finset A) (hit:Finset A)
    (balance:miss.card+hit.card=Fintype.card A) (quarterBound:Fintype.card A≤4*hit.card) [Nonempty A] :
    2*(Fintype.piFinset (fun _:Fin 3 => miss)).card<Fintype.card (Fin 3→A) := by
  have one : 4*miss.card≤3*Fintype.card A := by omega
  have cube := Nat.pow_le_pow_left one 3
  simp only [mul_pow] at cube
  have pos := Nat.pow_pos (Fintype.card_pos (α := A)) (n := 3)
  simp only [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fintype.card_fun]
  norm_num at cube; omega

end Paper7.NormalBarrier.StatePath

#print axioms Paper7.NormalBarrier.StatePath.quarter
#print axioms Paper7.NormalBarrier.StatePath.three_trials
