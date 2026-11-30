import Paper7.AlgebraPermissionMenuSchedule
import Paper7.AlgebraPermissionPhysicalConcentration
import Paper7.AlgebraPermissionRetainedQuads
import Paper7.AlgebraCommonBias

/-! Draw all menu coordinates and the surviving number together and keep
the actual singleton copy and orientation marks on the same array. -/
namespace Paper7.PermissionMenuRetained

open Finset MainAverage PairBias PermissionRetainedQuads PermissionRejectedPairs
  PermissionMenuSchedule DrawLaw TourSampling Real
open scoped BigOperators Classical

theorem signal {N L w:ℕ} (lp:0<L) (large:40≤N) :
    4*radius N L w ≤ (2/3:ℝ)*(N/20:ℕ)*(3*(CommonBias.scale w:ℝ)/(1600*L)) := by
  have size : (N:ℝ)≤40*(N/20:ℕ) := by exact_mod_cast (show N≤40*(N/20) by omega)
  have lp' : 0<(L:ℝ) := by exact_mod_cast lp
  let d:ℝ := (w.sqrt:ℝ)+1
  have dp:0<d := by dsimp [d];positivity
  unfold radius CommonBias.scale denominator
  push_cast
  change 4*((N:ℝ)/(1000000000*L*d))≤2/3*(N/20:ℕ)*(3*(1/(200*d))/(1600*L))
  field_simp [dp.ne',lp'.ne']
  nlinarith only [size,Nat.cast_nonneg (α:=ℝ) (N/20)]

variable {N L q:ℕ} {E J Q:Type} [Fintype E] [Fintype J] [Nonempty J] [Fintype Q]
  (e:Live N J≃E) (S:Finset E) [Nonempty S] (b:S→ℚ) (c:Q→E→Bool) (w:Q→ℕ)

omit [Fintype J] [Nonempty J] [Fintype Q] in
theorem from_observations (lp:0<L) (large:40≤N) (r2:2≤radius N L q)
    (width:∀i,0<w i ∧ w i≤q)
    (mass:99*Fintype.card E≤100*S.card)
    (cov:∀i,3*CommonBias.scale (w i)/(1600*L)≤
      |mean (fun x:S=>b x*PairBias.centered (fun y:S=>c i y.val) x)|)
    (joint:let fit:6*(N/20)≤N:=by omega
       let bias:=mask S b;let vals:=score S c
       ∃σ:Equiv.Perm (Fin N),∃marks:Fin (N/20)→PairRounding.Option J,∀i:Option Q,
       |((∑j,PermissionMarkedDraw.draw e vals i (DrawLaw.split (project (BlockSpread.actual fit j) σ)) (marks j)):ℚ)-
        ((N/20:ℕ):ℝ)*(mean (PermissionMarkedDraw.orient bias vals i):ℚ)|<
         radius N L q+8*(N/20:ℕ)/N) :
    let fit:6*(N/20)≤N := by omega
    ∃σ:Equiv.Perm (Fin N), ∃marks:Fin (N/20)→PairRounding.Option J,
      N/20≤2*(retained e S fit σ marks).card ∧ ∀i,
      (margin N L (w i):ℚ)≤|signed e S c fit σ marks i| ∧ N≤4000000000*L*margin N L (w i)*(w i).sqrt := by
  let k:=N/20
  let fit:6*k≤N := by dsimp [k];omega
  let r:=radius N L q
  obtain ⟨σ,marks,observed⟩:=joint
  letI : Nonempty E := ⟨(Classical.arbitrary S).val⟩
  have ep:(0:ℚ)<Fintype.card E := by exact_mod_cast Fintype.card_pos
  have fr : (99/100:ℚ)≤fraction S := (div_le_div_iff₀ (by norm_num) ep).mpr (by exact_mod_cast (mass.trans_eq (Nat.mul_comm ..)))
  have sf : (9/10:ℚ)≤(fraction S)^2 := (by norm_num : (9/10:ℚ)≤(99/100)^2).trans
    ((sq_le_sq₀ (by norm_num) ((by norm_num : (0:ℚ)≤99/100).trans fr)).mpr fr)
  let f:ℝ := fraction S
  have fs : (9/10:ℝ)≤f^2 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr sf
    push_cast at h
    exact h
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have change_ : 8*(k:ℝ)/N≤1 := (div_le_one np).mpr (by exact_mod_cast (show 8*k≤N by dsimp [k];omega))
  have den : 400≤denominator L q := by
    have := Nat.mul_le_mul_right (1000000000*L) (Nat.succ_le_succ (Nat.zero_le q.sqrt))
    unfold denominator
    nlinarith [Nat.zero_le q.sqrt,show 1≤L by omega,Nat.zero_le (L*q.sqrt)]
  have size:(N:ℝ)≤40*k := by exact_mod_cast (show N≤40*k by dsimp [k];omega)
  have small : r≤(k:ℝ)/10 := by
    apply (div_le_iff₀ (show (0:ℝ)<denominator L q by exact_mod_cast den_pos lp q)).mpr
    have d : (400:ℝ)≤denominator L q := by exact_mod_cast den
    have a := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) k)
    linarith only [a,size]
  obtain ⟨count,each⟩ := estimators S b c
  refine ⟨σ,marks,?_,fun i=>?_⟩
  · have h := (abs_lt.mp (observed none)).1
    rw [tally,count,Rat.cast_natCast,Rat.cast_pow] at h
    change -(r+8*(k:ℝ)/N)<((retained e S fit σ marks).card:ℝ)-k*f^2 at h
    have base := mul_le_mul_of_nonneg_left fs (Nat.cast_nonneg (α:=ℝ) k)
    have k2 : 2≤k := by dsimp [k];omega
    exact_mod_cast (show (k:ℝ)≤2*(retained e S fit σ marks).card by linarith only [base,h,change_,small,r2])
  · obtain ⟨floored,number⟩ := integer_margin lp (width i).1 (width i).2 r2
    refine ⟨?_,number⟩
    let V := mean (fun x:S=>b x*PairBias.centered (fun y:S=>c i y.val) x)
    let D : ℝ := signed e S c fit σ marks i
    let T : ℝ := (k:ℝ)*f^2*(V:ℝ)
    have att := observed (some i)
    rw [signed_eq,each,Rat.cast_mul,Rat.cast_pow] at att
    have err : |D-T|≤2*radius N L (w i) := by
      change |D-(k:ℝ)*(f^2*(V:ℝ))|<r+8*k/N at att
      rw [←mul_assoc] at att
      have rad := radius_mono N lp (width i).2
      change r≤radius N L (w i) at rad
      linarith only [att,change_,r2,rad]
    have cor : 3*(CommonBias.scale (w i):ℝ)/(1600*L)≤|(V:ℝ)| := by
      have h := (Rat.cast_le (K:=ℝ)).mpr (cov i)
      push_cast at h
      exact h
    have low : (2/3:ℝ)*k≤(k:ℝ)*f^2 := by
      rw [mul_comm (2/3:ℝ)]
      exact mul_le_mul_of_nonneg_left ((by norm_num : (2/3:ℝ)≤9/10).trans fs) (Nat.cast_nonneg _)
    have coef : 0≤3*(CommonBias.scale (w i):ℝ)/(1600*L) := by
      have a : (0:ℝ)<(CommonBias.scale (w i):ℝ) := by exact_mod_cast CommonBias.scale_pos (w i)
      positivity
    have strong : 4*radius N L (w i)≤|T| := by
      rw [show |T|=(k:ℝ)*f^2*|(V:ℝ)| by simp only [T,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),abs_of_nonneg (sq_nonneg f)]]
      exact (signal lp large).trans (mul_le_mul low cor coef (by positivity))
    have tri : |T|≤|D|+|D-T| := calc
      _ = |D-(D-T)| := by ring_nf
      _ ≤ _ := abs_sub ..
    have claim : (margin N L (w i):ℝ)≤|D| := by linarith only [tri,strong,err,floored]
    dsimp only [D] at claim
    exact_mod_cast claim

theorem attain (lp:0<L) (qp:0<q) (large:40≤N) (funds:ready N L q)
    (total:Fintype.card Q≤L*q) (width:∀i,0<w i ∧ w i≤q)
    (mass:99*Fintype.card E≤100*S.card) (bb:∀x,|b x|≤1)
    (cov:∀i,3*CommonBias.scale (w i)/(1600*L)≤
      |mean (fun x:S=>b x*PairBias.centered (fun y:S=>c i y.val) x)|) :
    let fit:6*(N/20)≤N := by omega
    ∃σ:Equiv.Perm (Fin N), ∃marks:Fin (N/20)→PairRounding.Option J,
      N/20≤2*(retained e S fit σ marks).card ∧ ∀i,
      (margin N L (w i):ℚ)≤|signed e S c fit σ marks i| ∧ N≤4000000000*L*margin N L (w i)*(w i).sqrt := by
  let k:=N/20
  let fit:6*k≤N := by dsimp [k];omega
  let r:=radius N L q
  have ⟨r2,tail⟩ := room lp qp funds
  have rpos : 0≤r := (by norm_num : (0:ℝ)≤2).trans r2
  have quantity:(Fintype.card (Option Q):ℝ)≤(L:ℝ)*q+1 := by
    rw [Fintype.card_option]
    exact_mod_cast Nat.add_le_add_right total 1
  have all_ : (∑ _i:Option Q,2*exp (-r^2/(40*N)))<1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right quantity (by positivity)).trans_lt (by simpa only [mul_left_comm,mul_assoc,mul_comm,r] using tail)
  apply from_observations e S b c w lp large r2 width mass cov
  exact PermissionPhysicalConcentration.common e (mask S b) (score S c) fit
    (bias_cap S b bb) (limit S c) (by omega) (fun _=>r) (fun _=>rpos) all_

#print axioms signal
#print axioms attain
end Paper7.PermissionMenuRetained
