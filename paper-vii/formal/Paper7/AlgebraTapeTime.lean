import Paper7.AlgebraTapeBoundaries

/-! Distinct spatial cuts charge an actual unit head move at most
once. Averaging on the common positive law proves a cubic one-tape
constraint for every uniform arrangement of the source signs. -/

namespace Paper7.TapeInput
open OneTape PrivateMessages Finset MainAverage TourSampling
open scoped Classical BigOperators
variable {I:Type} [Fintype I] {b n:ℕ} {Γ:Type}

theorem only_boundary (p:ℤ) (d:Dir) (h:ℤ) (yes:side h (d.next p)≠side h p):
    h=min p (d.next p):=by
  by_cases a:p≤h <;> by_cases z:d.next p≤h <;> simp [side,a,z] at yes <;> cases d <;> simp [Dir.next] at * <;> omega

theorem unit_charge (points:I ↪ ℤ) (p:ℤ) (d:Dir):
    (∑i:I,if side (points i) (d.next p)=side (points i) p then (0:ℕ) else 1)≤1:=by
  classical
  let A:=univ.filter (fun i=>side (points i) (d.next p)≠side (points i) p)
  have card:A.card≤1:=card_le_one.mpr (fun x hx y hy=>points.injective ((only_boundary p d _ (mem_filter.mp hx).2).trans
    (only_boundary p d _ (mem_filter.mp hy).2).symm))
  rw [show (∑i:I,if side (points i) (d.next p)=side (points i) p then (0:ℕ) else 1)=A.card by
    dsimp [A];rw [card_filter];apply sum_congr rfl;intro i _;by_cases eq:side (points i) (d.next p)=side (points i) p <;> simp [eq]]
  exact card

theorem step_charge (points:I ↪ ℤ) {δ:Machine b Γ} {c:Config b Γ} (e:Execution δ c):
    (∑i,e.crossings (points i))≤e.steps:=by
  induction e with
  | stop _=>simp [Execution.crossings,Execution.steps]
  | @step c q w d cmd tail ih=>
    simp only [Execution.crossings,Execution.steps,sum_add_distrib]
    exact Nat.add_le_add ih (unit_charge points c.pos d)

variable (loc:Edge n ↪ ℤ) (fixed:ℤ→Γ) (ink:Edge n→Bool→Γ) (start:ℤ) (init:Bits b)
  (δ:Machine b Γ) (E:(g:Data n)→Execution δ (config loc fixed ink start init g))
  (correct:∀g,(E g).answer=true↔contains g)

include correct in
theorem expected (large:4096≤n+1):
    (m n/3:ℕ)*((n+1:ℕ)/26-2:ℚ)≤
      (b+1:ℕ)*mean (fun c:TourSampling.Cycle n=>((E (adjacency c)).steps:ℚ)):=by
  let J:=Fin (m n/3)
  let N:ℚ:=(n+1:ℕ)
  let bits:ℚ:=(b+1:ℕ)
  let charge (c:TourSampling.Cycle n) (i:J):ℚ:=(E (adjacency c)).crossings (cuts loc i)
  have per(i:J):N/26-2≤bits*mean (fun c=>charge c i):=by
    have v:=positive_cost loc fixed ink start init δ E (cuts loc i) correct large (balanced loc i).1 (balanced loc i).2
    change N/26≤bits*mean (fun c=>charge c i)+2 at v
    linarith only [v]
  have bd:=sum_le_sum (s:=univ) (fun i _=>per i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,J,←mul_sum,←mean_sum] at bd
  have pointwise(c:TourSampling.Cycle n):(∑i:J,charge c i)≤((E (adjacency c)).steps:ℚ):=by
    dsimp only [charge];exact_mod_cast step_charge (cuts loc) (E (adjacency c))
  exact bd.trans (mul_le_mul_of_nonneg_left (mean_mono pointwise) (by dsimp [bits];positivity))

include correct in
theorem cubic (large:4096≤n+1):
    ((n+1:ℕ):ℚ)^3≤208*(b+1:ℕ)*mean (fun c:TourSampling.Cycle n=>((E (adjacency c)).steps:ℚ)):=by
  let N:ℚ:=(n+1:ℕ)
  have lb:=expected loc fixed ink start init δ E correct large
  have mm:m n=(n+1)*n:=by rw [m,CopyCuts.edge_card];simp
  have count:(n+1)^2≤4*(m n/3):=by
    have v:m n/3*3+m n%3=m n:=Nat.div_add_mod' _ _
    have rem:m n%3<3:=Nat.mod_lt _ (by decide)
    have pos:0≤(n-10)*(n-10):=Nat.zero_le _
    have en:n-10+10=n:=by omega
    nlinarith only [v,mm,rem,large,pos,en]
  have cN:N^2≤4*((m n/3:ℕ):ℚ):=by dsimp only [N];exact_mod_cast count
  have low:N/52≤N/26-2:=by
    dsimp [N];push_cast
    have h:(4096:ℚ)≤(n:ℚ)+1:=by exact_mod_cast large
    linarith only [h]
  have pn:0≤N:=by dsimp [N];positivity
  have pc:0≤((m n/3:ℕ):ℚ):=by positivity
  change ↑(m n/3)*(N/26-2)≤(b+1:ℕ)*_ at lb
  have z:=mul_le_mul cN low (show 0≤N/52 by positivity) (show 0≤4*((m n/3:ℕ):ℚ) by positivity)
  change N^3≤_
  nlinarith only [z,lb]

#print axioms unit_charge
#print axioms step_charge
#print axioms expected
#print axioms cubic
end Paper7.TapeInput
