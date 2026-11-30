import Paper7.FinitePrecisionPromiseCoordinates
import Paper7.FinitePrecisionPromiseWordLinear

/-! Smith-coordinate tests, a genuine word-linear separating certificate
on negative instances, and the attained exact price of a terminal quotient. -/

namespace Paper7.PromisePrecision

open FinitePrecision
open TruncatedProbeMenu (Base reduce)

variable {S : Type*}

theorem scalar_image (p t:ℕ) (z:Word p) :
    (∃v:Base,(2:Base)^t∣v ∧ reduce p v=z) ↔ 2^(min t p)∣z.val := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (reduce_value_dvd (min_le_right t p) v).mpr ((pow_dvd_pow (2:Base) (min_le_left t p)).trans hv)
  · intro h
    by_cases ht:t≤p
    · rw [min_eq_left ht] at h
      refine ⟨(z.val:Base),?_,by simp⟩
      apply (reduce_value_dvd ht _).mp
      simpa using h
    · rw [min_eq_right (by omega : p≤t)] at h
      have he : z=0 := by
        apply ZMod.val_injective
        rw [ZMod.val_zero]
        by_contra! hz
        exact (not_le_of_gt (ZMod.val_lt z)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h)
      exact ⟨0,dvd_zero _,by rw [map_zero,he]⟩

theorem word_inverse (U:(S→Base)≃ₗ[Base](S→Base)) (p:ℕ) (f:S→Word p) :
    wordMap U.symm.toLinearMap p (wordMap U.toLinearMap p f)=f := by
  change wordMap U.symm.toLinearMap p (reduceVec p (U (liftVec p f)))=_
  rw [wordMap_reduce]
  change reduceVec p (U.symm (U (liftVec p f)))=_
  rw [U.symm_apply_apply,reduce_lift]

theorem coordinate_image (U:(S→Base)≃ₗ[Base](S→Base)) (t:S→ℕ) (p:ℕ) (f:S→Word p) :
    (∃v:S→Base,(∀i,(2:Base)^(t i)∣U v i) ∧ reduceVec p v=f) ↔
    ∀i,2^(min (t i) p)∣(wordMap U.toLinearMap p f i).val := by
  constructor
  · rintro ⟨v,h,rfl⟩ i
    rw [wordMap_reduce]
    exact (scalar_image p (t i) _).mp ⟨U v i,h i,rfl⟩
  · intro h
    choose y hy ey using fun i=>(scalar_image p (t i) _).mpr (h i)
    have e : reduceVec p y=wordMap U.toLinearMap p f := funext ey
    refine ⟨U.symm y,fun i=>by rw [U.apply_symm_apply];exact hy i,?_⟩
    have h':=congrArg (wordMap U.symm.toLinearMap p) e
    rwa [wordMap_reduce,word_inverse] at h'

variable {I : Type*}

theorem program_coordinate_test (raw:I→S→ℤ) (L:List ℕ) (p:ℕ) (f:S→Word p)
    (c:Coordinates (scheduleOrder raw L).toSubmodule) :
    Program raw L p f ↔ ∀i,2^(min (c.depth i) p)∣(wordMap c.change.toLinearMap p f i).val := by
  rw [arbitrary_promise_iff,←coordinate_image]
  exact exists_congr fun v=>and_congr (c.membership v) ⟨funext,congrFun⟩

theorem terminal_coordinate_test (raw:I→S→ℤ) (L:List ℕ) (p a:ℕ) (f:S→Word p)
    (c:Coordinates (scheduleOrder raw L).toSubmodule) :
    Terminal raw L p a f ↔ ∀i,2^(min (c.depth i-a) p)∣(wordMap c.change.toLinearMap p f i).val := by
  rw [promise_terminal_iff,←coordinate_image]
  exact exists_congr fun v=>and_congr (c.quotient_iff a v) ⟨funext,congrFun⟩

theorem negative_certificate (raw:I→S→ℤ) (L:List ℕ) (p:ℕ) (f:S→Word p)
    (c:Coordinates (scheduleOrder raw L).toSubmodule) (hf:¬Program raw L p f) :
    ∃ell:(S→Word p)→ₗ[Word p]Word p,ell f≠0 ∧ ∀g,Program raw L p g→ell g=0 := by
  classical
  obtain ⟨i,hi⟩:=not_forall.mp (fun h=>hf ((program_coordinate_test raw L p f c).mpr h))
  let d:=min (c.depth i) p
  let ell:(S→Word p)→ₗ[Word p]Word p:=
    (2:Word p)^(p-d) • (LinearMap.proj i).comp (wordMap c.change.toLinearMap p)
  have hz (g:S→Word p) : ell g=0 ↔ 2^d∣(wordMap c.change.toLinearMap p g i).val :=
    shift_annihilator p d (min_le_right ..) _
  exact ⟨ell,fun he=>hi ((hz f).mp he),fun g hg=>(hz g).mpr ((program_coordinate_test raw L p g c).mp hg i)⟩

def rowDefect (p t:ℕ) (z:Word p) := if z.val=0 then 0 else t-z.val.factorization 2

theorem row_price_iff (p t a:ℕ) (z:Word p) :
    2^(min (t-a) p)∣z.val ↔ rowDefect p t z≤a := by
  by_cases h:z.val=0
  · simp [rowDefect,h]
  · have hv : z.val.factorization 2<p := by
      by_contra! he
      exact (not_le_of_gt (ZMod.val_lt z)) (Nat.le_of_dvd (Nat.pos_of_ne_zero h)
        ((Nat.prime_two.pow_dvd_iff_le_factorization h).mpr he))
    rw [Nat.prime_two.pow_dvd_iff_le_factorization h,rowDefect,if_neg h]
    omega

variable [Fintype S]

noncomputable def terminalCost {A:Submodule Base (S→Base)} (c:Coordinates A) (p:ℕ) (f:S→Word p) :=
  Finset.univ.sup (fun i=>rowDefect p (c.depth i) (wordMap c.change.toLinearMap p f i))

theorem least_promise_terminal (raw:I→S→ℤ) (L:List ℕ) (p:ℕ) (f:S→Word p)
    (c:Coordinates (scheduleOrder raw L).toSubmodule) :
    IsLeast {a | Terminal raw L p a f} (terminalCost c p f) := by
  have h (a:ℕ) : Terminal raw L p a f ↔ terminalCost c p f≤a := by
    rw [terminal_coordinate_test raw L p a f c,terminalCost,Finset.sup_le_iff]
    simp only [Finset.mem_univ,forall_true_left,row_price_iff]
  exact ⟨(h _).mpr le_rfl,fun a ha=>(h a).mp ha⟩

theorem negative_instance [DecidableEq S] (raw:I→S→ℤ) (hd:DistinctRows raw) (L:List ℕ)
    (p:ℕ) (f:S→Word p) (hf:¬Program raw L p f) :
    ∃ell:(S→Word p)→ₗ[Word p]Word p,ell f≠0 ∧ ∀g,Program raw L p g→ell g=0 := by
  obtain ⟨c,_⟩:=schedule_coordinates raw hd L
  exact negative_certificate raw L p f c hf

#print axioms program_coordinate_test
#print axioms least_promise_terminal
#print axioms negative_instance

end Paper7.PromisePrecision
