import Paper7.AlgebraSourceFourSpread

/-! The printed 16/N collision budget for two independent ordered
four-tuples, before conditioning them to form two disjoint blocks. -/
namespace Paper7.SourceFourCollision
open Finset MainAverage DrawLaw
open scoped Classical BigOperators

private theorem factorial_slack {N:ℕ} (large:8≤N):
    N*((N.descFactorial 4)^2-N.descFactorial 8)≤16*(N.descFactorial 4)^2:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le large
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero]
  rw [show 8+n-1=7+n by omega,show 8+n-2=6+n by omega,show 8+n-3=5+n by omega,
      show 8+n-4=4+n by omega,show 8+n-5=3+n by omega,show 8+n-6=2+n by omega,show 8+n-7=1+n by omega]
  rw [Nat.mul_sub];ring_nf;omega

theorem ratio {N:ℕ} (large:8≤N):
    1-(N.descFactorial 8:ℚ)/(N.descFactorial 4:ℚ)^2≤16/N:=by
  have cards : N.descFactorial 8 ≤ (N.descFactorial 4)^2 := by
    have h := Fintype.card_le_of_embedding
      (DrawLaw.inclusion (A:=End4) (B:=End4) (V:=Fin N))
    simpa [Fintype.card_embedding_eq,End4,pow_two] using h
  have dp : (0:ℚ)<(N.descFactorial 4:ℚ)^2 := by
    have p:0<N.descFactorial 4:=Nat.descFactorial_pos.mpr (by omega)
    positivity
  have np : (0:ℚ)<N := by exact_mod_cast (show 0<N by omega)
  have h : (N:ℚ)*((N.descFactorial 4:ℚ)^2-N.descFactorial 8)≤16*(N.descFactorial 4:ℚ)^2 := by
    exact_mod_cast (by simpa only [Nat.cast_sub cards] using factorial_slack large)
  apply (le_div_iff₀ np).mpr
  rw [←div_self dp.ne',←sub_div,div_mul_eq_mul_div]
  apply (div_le_iff₀ dp).mpr
  nlinarith only [h]

theorem omitted {N:ℕ} (large:8≤N):
    let pool := (univ : Finset (End8↪Fin N)).map DrawLaw.inclusion
    mean (fun z : (End4↪Fin N)×(End4↪Fin N) => indicator (z∉pool))≤16/N:=by
  let pool := (univ : Finset (End8↪Fin N)).map DrawLaw.inclusion
  have hcard : pool.card = N.descFactorial 8 := by simp [pool,End8,End4,Fintype.card_embedding_eq]
  have total : Fintype.card ((End4↪Fin N)×(End4↪Fin N)) = (N.descFactorial 4)^2 := by
    simp [End4,Fintype.card_embedding_eq,pow_two]
  have subcard : pool.card ≤ Fintype.card ((End4↪Fin N)×(End4↪Fin N)) := card_le_univ pool
  have numerator : (∑ z : (End4↪Fin N)×(End4↪Fin N), indicator (z∉pool)) =
      Fintype.card ((End4↪Fin N)×(End4↪Fin N))-(pool.card:ℚ) := by
    simp only [indicator,sum_boole]
    rw [show univ.filter (fun z => z∉pool) = univ \ pool by ext z;simp]
    rw [card_sdiff_of_subset (subset_univ pool),card_univ,Nat.cast_sub subcard]
  have positive : (0:ℚ) < (N.descFactorial 4:ℚ)^2 := by
    have p:0<N.descFactorial 4:=Nat.descFactorial_pos.mpr (by omega)
    positivity
  change (∑ z : (End4↪Fin N)×(End4↪Fin N), indicator (z∉pool)) /
      (Fintype.card ((End4↪Fin N)×(End4↪Fin N)):ℚ) ≤ _
  rw [numerator,hcard,total,Nat.cast_pow,sub_div,div_self positive.ne']
  exact ratio large

#print axioms ratio
#print axioms omitted
end Paper7.SourceFourCollision
