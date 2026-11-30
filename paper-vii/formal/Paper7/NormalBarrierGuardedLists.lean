import Paper7.NormalBarrierRecordMatching
import Paper7.NormalBarrierRecordSplit

/-! A candidate may compute correctly only on a stated domain
rectangle. Clip each marginal list using its own actual size, before
combining them. Only the observable complete local lists are charged. -/

noncomputable section
namespace Paper7.NormalBarrier.Records
open scoped BigOperators
open DNNF Crossing
variable {V:Type} [Fintype V] [DecidableEq V] {G:Graph V}

def clip {A J:Type} [Fintype J] (P:J→A→Prop) (D:A→Prop) (t:ℝ) (j:J) (x:A) :=
  P j x∧D x∧(active P x:ℝ)≤t

theorem clip_count {A J:Type} [Fintype J] (P:J→A→Prop) (D:A→Prop) (t:ℝ) (ht:0≤t) (x:A) :
    (active (clip P D t) x:ℝ)≤t := by
  classical
  by_cases ok:(active P x:ℝ)≤t
  · have sub : Finset.univ.filter (fun j => clip P D t j x)⊆Finset.univ.filter (fun j => P j x) :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.1⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card sub)).trans ok
  · have empty : Finset.univ.filter (fun j => clip P D t j x)=∅ := by simp [clip,ok]
    simpa only [active,empty,Finset.card_empty,Nat.cast_zero] using ht

theorem clip_marginal {I J:Type} [Fintype I] [DecidableEq I] [Fintype J] (P:J→(I→Bool)→Prop)
    (D:(I→Bool)→Prop) (t:ℝ) (ht:0≤t) {p:ℝ} (hp:0≤p) (hp':p≤1) :
    ∑j,mass (mu p) (clip P D t j)≤t := by
  rw [marginal]
  calc
    _ ≤ ∑x:I→Bool,mu p x*t := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (clip_count P D t ht x) (mu_nonneg hp hp' _))
    _ = _ := by rw [←Finset.sum_mul,prob_all,one_mul]

structure Context (G:Graph V) where
  side : Finset V
  records : ℕ
  left : Fin records→(side→Bool)→Prop
  right : Fin records→(↥(sideᶜ:Finset V)→Bool)→Prop
  domL : (side→Bool)→Prop
  domR : (↥(sideᶜ:Finset V)→Bool)→Prop
  faithful : ∀z,rectangle side domL domR z→(G.pos z ↔ ∃j,rectangle side (left j) (right j) z)

def Context.low (C:Context G) (t:ℝ) (z:V→Bool) :=
  rectangle C.side C.domL C.domR z ∧ (active C.left ((parts C.side z).1):ℝ)≤t ∧ (active C.right ((parts C.side z).2):ℝ)≤t

theorem low_mass (C:Context G) (M:Matching G C.side) {p t:ℝ} (hp:0≤p) (hp':p≤1) (ht:0≤t) :
    mass (mu p) (fun z => G.pos z∧C.low t z)≤t*Real.sqrt ((1-p)^M.edges.card) := by
  let A := clip C.left C.domL t
  let B := clip C.right C.domR t
  let R (j:Fin C.records) := rectangle C.side (A j) (B j)
  have covering (z:V→Bool) (yes:G.pos z∧C.low t z) : ∃j,R j z := by
    obtain ⟨j,jl,jr⟩ := (C.faithful z yes.2.1).mp yes.1
    exact ⟨j,⟨jl,yes.2.1.1,yes.2.2.1⟩,jr,yes.2.1.2,yes.2.2.2⟩
  have sound (j:Fin C.records) (z:V→Bool) (r:R j z) : G.pos z :=
    (C.faithful z ⟨r.1.2.1,r.2.2.1⟩).mpr ⟨j,r.1.1,r.2.1⟩
  let u (j:Fin C.records) := mass (mu p) (A j)
  let v (j:Fin C.records) := mass (mu p) (B j)
  have u0 (j) : 0≤u j := mass_nonneg (mu_nonneg hp hp') _
  have v0 (j) : 0≤v j := mass_nonneg (mu_nonneg hp hp') _
  have us : ∑j,u j≤t := clip_marginal C.left C.domL _ ht hp hp'
  have vs : ∑j,v j≤t := clip_marginal C.right C.domR _ ht hp hp'
  have sc := Real.sqrt_le_sqrt (mul_le_mul us vs (Finset.sum_nonneg (fun j _ => v0 j)) ht)
  rw [←sq,Real.sqrt_sq ht] at sc
  calc
    _ ≤ ∑j,mass (mu p) (R j) := mass_cover (mu_nonneg hp hp') covering
    _ = ∑j,u j*v j := Finset.sum_congr rfl (fun j _ => rectangle_mass C.side p (A j) (B j))
    _ ≤ _ := sum_products u v _ u0 v0 (fun j => safe_cut M p hp hp' (A j) (B j) (sound j))
    _ ≤ _ := (mul_le_mul_of_nonneg_left sc (Real.sqrt_nonneg _)).trans_eq (mul_comm ..)

def positiveWeight (G:Graph V) (p:ℝ) (z:V→Bool) := mu p z*ind (G.pos z)/mass (mu p) G.pos

theorem cond_mass (G:Graph V) (p:ℝ) (Q:(V→Bool)→Prop) :
    mass (positiveWeight G p) Q=mass (mu p) (fun z => G.pos z∧Q z)/mass (mu p) G.pos := by
  simp only [mass,positiveWeight,ind_and,Finset.sum_div,mul_div_right_comm,mul_assoc]

theorem cond_total (G:Graph V) (p:ℝ) (pos:0<mass (mu p) G.pos) : ∑z,positiveWeight G p z=1 := by
  rw [←div_self (ne_of_gt pos),mass,Finset.sum_div]; rfl

theorem cond_nonneg (G:Graph V) {p:ℝ} (hp:0≤p) (hp':p≤1) (z:V→Bool) : 0≤positiveWeight G p z :=
  div_nonneg (mul_nonneg (mu_nonneg hp hp' z) (ind_nonneg _)) (mass_nonneg (mu_nonneg hp hp') _)

section Ordered
variable {W:Type} [Fintype W] [LinearOrder W] {H:Graph W}

theorem cond_low (C:Context H) (M:Matching H C.side) {p t:ℝ} (hp:0≤p) (hp':p<1) (ht:0≤t) :
    mass (positiveWeight H p) (C.low t)≤t*(Real.sqrt ((1-p)^M.edges.card)/(1-p^2)^(graphEdges H).card) := by
  have positive : 0<(1-p^2)^(graphEdges H).card := pow_pos (by nlinarith [mul_pos (sub_pos.mpr hp') (by linarith : 0<1+p)]) _
  have lower := positive_mass H hp hp'.le
  rw [cond_mass,←mul_div_assoc]
  exact (div_le_div_of_nonneg_right (low_mass C M hp hp'.le ht) (positive.trans_le lower).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg ht (Real.sqrt_nonneg _)) positive lower)

end Ordered

end Paper7.NormalBarrier.Records

#print axioms Paper7.NormalBarrier.Records.cond_low
