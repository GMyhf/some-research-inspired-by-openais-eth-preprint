import Paper7.FinitePrecisionDepth

/-! Sharp joint price of a bounded number of public quotient phases.
A discrete supporting-line inequality proves the minimum cumulative loss
without appealing to an unproved balancing algorithm. -/

namespace Paper7.FinitePrecision

def blockPrice (h : ℕ) := 2^h-1

def balancedCaps (d q r : ℕ) : List ℕ :=
  List.replicate (d-r) (blockPrice q) ++ List.replicate r (blockPrice (q+1))

def capPeak : List ℕ→ℕ
  | [] => 0
  | a::l => max a (capPeak l)

def optimalLoss (d q r : ℕ) := (d-r)*blockPrice q+r*blockPrice (q+1)
def optimalPeak (q r : ℕ) := blockPrice (q+(if r=0 then 0 else 1))

private theorem price_add_one (s : ℕ) : blockPrice s+1=2^s := by
  have hd : 0<2^s := by positivity
  simp only [blockPrice];omega

private theorem price_step (s : ℕ) : blockPrice (s+1)=blockPrice s+2^s := by
  have h := price_add_one s
  simp only [blockPrice,pow_succ] at *
  omega

private theorem price_mono {s t : ℕ} (h : s≤t) : blockPrice s≤blockPrice t :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) h) 1

theorem depth_append (l r : List ℕ) : depthOfSchedule (l++r)=depthOfSchedule l+depthOfSchedule r := by
  induction l with
  | nil => simp [depthOfSchedule]
  | cons a l ih => simp only [List.cons_append,depthOfSchedule,ih];omega

theorem depth_replicate (n a : ℕ) : depthOfSchedule (List.replicate n a)=n*Nat.log 2 (a+1) := by
  induction n with
  | zero => simp [depthOfSchedule]
  | succ n ih => simp [List.replicate_succ,depthOfSchedule,ih,Nat.succ_mul]

private theorem capPeak_le {l : List ℕ} {m : ℕ} : capPeak l≤m ↔ ∀ a∈l,a≤m := by
  induction l with
  | nil => simp [capPeak]
  | cons a l ih => simp [capPeak,ih]

theorem balanced_caps_profile (d q r : ℕ) (hr : r≤d) :
    (balancedCaps d q r).length=d ∧ depthOfSchedule (balancedCaps d q r)=d*q+r ∧
    (balancedCaps d q r).sum=optimalLoss d q r ∧ capPeak (balancedCaps d q r)≤optimalPeak q r := by
  have hdr := Nat.sub_add_cancel hr
  constructor
  · simpa [balancedCaps] using hdr
  constructor
  · simp only [balancedCaps,depth_append,depth_replicate,price_add_one,Nat.log_pow (by decide : 1<2)]
    rw [Nat.mul_add,Nat.mul_one,←Nat.add_assoc,←Nat.add_mul,hdr]
  constructor
  · simp [balancedCaps,optimalLoss]
  · apply capPeak_le.mpr
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨_,eq⟩ := List.mem_replicate.mp h
      rw [eq]
      exact price_mono (Nat.le_add_right _ _)
    · obtain ⟨hn,eq⟩ := List.mem_replicate.mp h
      simp [eq,optimalPeak,hn]

private theorem price_support (q a : ℕ) :
    blockPrice q + Nat.log 2 (a+1)*2^q ≤ a+q*2^q := by
  let s := Nat.log 2 (a+1)
  have hpow : 2^s≤a+1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero a)
  have hp := price_add_one q
  by_cases h : q≤s
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h
    have hlin : t+1≤2^t := Nat.lt_two_pow_self
    have hm := Nat.mul_le_mul_right (2^q) hlin
    rw [ht,pow_add] at hpow
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (2^t)] at hm
    change blockPrice q+s*2^q≤_
    rw [ht,Nat.add_mul]
    omega
  · have hm := Nat.mul_le_mul_right (2^q) (by omega : s+1≤q)
    rw [Nat.add_mul,Nat.one_mul] at hm
    change blockPrice q+s*2^q≤_
    omega

private theorem sum_support (q : ℕ) (l : List ℕ) :
    l.length*blockPrice q+depthOfSchedule l*2^q≤l.sum+(l.length*q)*2^q := by
  induction l with
  | nil => simp [depthOfSchedule]
  | cons a l ih =>
    simp only [List.length_cons,Nat.succ_mul,depthOfSchedule,List.sum_cons,Nat.add_mul]
    have h := price_support q a
    omega

private theorem depth_peak (l : List ℕ) :
    depthOfSchedule l≤l.length*Nat.log 2 (capPeak l+1) := by
  induction l with
  | nil => simp [depthOfSchedule]
  | cons a l ih =>
    simp only [depthOfSchedule,capPeak,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add
      (ih.trans (Nat.mul_le_mul_left _ (Nat.log_mono_right (Nat.succ_le_succ (le_max_right _ _)))))
      (Nat.log_mono_right (Nat.succ_le_succ (le_max_left _ _)))

theorem lower_balanced_caps {d q r : ℕ} (hd : 0<d) (hr : r<d)
    (l : List ℕ) (hlen : l.length≤d) (hw : d*q+r≤depthOfSchedule l) :
    optimalLoss d q r≤l.sum ∧ optimalPeak q r≤capPeak l := by
  have hpad := sum_support q (l++List.replicate (d-l.length) 0)
  simp only [List.length_append,List.length_replicate,depth_append,depth_replicate,
    Nat.zero_add,Nat.log_one_right,Nat.mul_zero,Nat.add_zero,List.sum_append,List.sum_replicate_nat] at hpad
  rw [Nat.add_sub_of_le hlen] at hpad
  have hdepth : d*q+r≤d*Nat.log 2 (capPeak l+1) :=
    hw.trans ((depth_peak l).trans (Nat.mul_le_mul_right _ hlen))
  constructor
  · have hm := Nat.mul_le_mul_right (2^q) hw
    rw [Nat.add_mul] at hm
    have ha : optimalLoss d q r=d*blockPrice q+r*2^q := by
      unfold optimalLoss
      rw [price_step,Nat.mul_add,←Nat.add_assoc,←Nat.add_mul,Nat.sub_add_cancel hr.le]
    rw [ha]
    omega
  · have hp : 2^(Nat.log 2 (capPeak l+1))≤capPeak l+1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
    have hlog : q+(if r=0 then 0 else 1) ≤ Nat.log 2 (capPeak l+1) := by
      by_cases h0 : r=0
      · simp only [h0,↓reduceIte,Nat.add_zero] at *
        exact Nat.le_of_mul_le_mul_left hdepth hd
      · simp only [h0,↓reduceIte]
        by_contra! hn
        have h := Nat.mul_le_mul_left d (by omega : Nat.log 2 (capPeak l+1)≤q)
        omega
    have h := Nat.pow_le_pow_right (by decide : 0<2) hlog
    have he := h.trans hp
    unfold optimalPeak blockPrice
    exact Nat.sub_le_of_le_add he

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {side : ι→ℕ}

/-- A single balanced schedule reaches both minima. The converse applies to
any schedule with at most d phases, including shorter schedules. -/
theorem sharp_phase_prices {d : ℕ} (hd : 0<d) (w : ℕ) (f : Box side→Word w) :
    let ρ := precisionDepth w f
    let q := ρ/d
    let r := ρ%d
    Staged side (balancedCaps d q r) w f ∧
      (balancedCaps d q r).length=d ∧ (balancedCaps d q r).sum=optimalLoss d q r ∧
      capPeak (balancedCaps d q r)=optimalPeak q r ∧
      ∀ cs, cs.length≤d → Staged side cs w f → optimalLoss d q r≤cs.sum ∧ optimalPeak q r≤capPeak cs := by
  dsimp only
  set ρ := precisionDepth w f
  have hdiv := Nat.div_add_mod ρ d
  have hr := Nat.mod_lt ρ hd
  obtain ⟨hl,hdep,hloss,hpeak⟩ := balanced_caps_profile d (ρ/d) (ρ%d) hr.le
  have hs : Staged side (balancedCaps d (ρ/d) (ρ%d)) w f :=
    (staged_iff_depth_le _ _ _).mpr (by rw [hdep,hdiv])
  have lower (cs : List ℕ) (hc : cs.length≤d) (hf : Staged side cs w f) :
      optimalLoss d (ρ/d) (ρ%d)≤cs.sum ∧ optimalPeak (ρ/d) (ρ%d)≤capPeak cs := by
    apply lower_balanced_caps hd hr _ hc
    rw [hdiv]
    exact (staged_iff_depth_le _ _ _).mp hf
  exact ⟨hs,hl,hloss,le_antisymm hpeak (lower _ hl.le hs).2,lower⟩

#print axioms balanced_caps_profile
#print axioms lower_balanced_caps
#print axioms sharp_phase_prices

end Paper7.FinitePrecision
