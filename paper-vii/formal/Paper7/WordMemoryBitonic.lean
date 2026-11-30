import Paper7.WordMemoryConsistency

/-! Batcher's fixed data-oblivious bitonic comparator network. The zero–one
proof treats each threshold's set of true positions as a cyclic interval.
All compare-exchanges and half reversals have fixed public wiring. -/
namespace Paper7.WordSimulation.Bitonic

def slots : ℕ → ℕ
  | 0 => 1
  | k+1 => slots k + slots k

theorem slots_pow (k : ℕ) : slots k = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [slots,ih,pow_succ,Nat.mul_two]

theorem slots_pos (k : ℕ) : 0 < slots k := by rw [slots_pow]; exact Nat.two_pow_pos _

def joinAt (h : ℕ) (a b : ℕ → α) (i : ℕ) := if i < h then a i else b (i-h)

inductive Net : ℕ → Type
  | id : Net k
  | half (a b : Net k) : Net (k+1)
  | cross (k : ℕ) : Net (k+1)
  | reverseRight (k : ℕ) : Net (k+1)
  | seq (a b : Net k) : Net k

def Net.run {α : Type} [LinearOrder α] : {k : ℕ} → Net k → (ℕ → α) → ℕ → α
  | _,.id,x => x
  | _,.seq a b,x => b.run (a.run x)
  | _,.half (k := k) a b,x => joinAt (slots k) (a.run x) (b.run (fun i => x (i+slots k)))
  | _,.cross k,x => joinAt (slots k) (fun i => min (x i) (x (i+slots k)))
      (fun i => max (x i) (x (i+slots k)))
  | _,.reverseRight k,x => joinAt (slots k) x (fun i => x (slots k - 1 - i + slots k))

def Net.comparators : {k : ℕ} → Net k → ℕ
  | _,.id => 0
  | _,.reverseRight _ => 0
  | _,.cross k => slots k
  | _,.half a b => a.comparators + b.comparators
  | _,.seq a b => a.comparators + b.comparators

def merge : (k : ℕ) → Net k
  | 0 => .id
  | k+1 => .seq (.cross k) (.half (merge k) (merge k))

def sort : (k : ℕ) → Net k
  | 0 => .id
  | k+1 => .seq (.seq (.half (sort k) (sort k)) (.reverseRight k)) (merge (k+1))

theorem merge_comparators (k : ℕ) : 2*(merge k).comparators = k*slots k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [merge,Net.comparators,slots,Nat.succ_mul,Nat.mul_add]
    omega

theorem sort_comparators (k : ℕ) : 4*(sort k).comparators = k*(k+1)*slots k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 4*(((sort k).comparators+(sort k).comparators+0)+(merge (k+1)).comparators) = _
    rw [add_zero,show 4*((sort k).comparators+(sort k).comparators+(merge (k+1)).comparators) =
      (4*(sort k).comparators)*2+(2*(merge (k+1)).comparators)*2 by ring,
      ih,merge_comparators,slots]
    ring

/-- A bitonic threshold on n wires has a cyclic interval of d ones. -/
def Arc (n s d i : ℕ) := (i+s)%n < d

/-- After comparing opposite positions in the circle, the conjunction and
disjunction are shorter arcs on the half-circle, of the exact lengths below. -/
theorem split_arc (h s d i : ℕ) (hh : 0 < h) :
    ((Arc (h+h) s d i ∧ Arc (h+h) s d (i+h)) ↔ Arc h s (d-h) i) ∧
    ((Arc (h+h) s d i ∨ Arc (h+h) s d (i+h)) ↔ Arc h s (min d h) i) := by
  let x := (i+s)%(h+h)
  have hx : x < h+h := Nat.mod_lt _ (by omega)
  have hdiv : h ∣ h+h := dvd_add dvd_rfl dvd_rfl
  have xmod : (i+s)%h = x%h := (Nat.mod_mod_of_dvd _ hdiv).symm
  have rot : (i+h+s)%(h+h) = (x+h)%(h+h) := by
    rw [show i+h+s=(i+s)+h by omega]
    exact (Nat.mod_add_mod _ _ _).symm
  change ((x < d ∧ _ < d) ↔ _ < _) ∧ ((x < d ∨ _ < d) ↔ _ < _)
  rw [rot,xmod]
  by_cases l : x < h
  · rw [Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt (show x+h < h+h by omega)]
    omega
  · have xsmall : x-h<h := by omega
    rw [Nat.mod_eq_sub_mod (by omega : h ≤ x),Nat.mod_eq_of_lt xsmall,
      Nat.mod_eq_sub_mod (by omega : h+h ≤ x+h),
      show x+h-(h+h)=x-h by omega,Nat.mod_eq_of_lt (show x-h<h+h by omega)]
    omega

/-- A sorted list of d ones occupies the last d positions. -/
def Suffix (n d i : ℕ) := n ≤ i+d

/-- Correctness of the merge for every linearly ordered data type and every
threshold. The bound on d is the size of its given cyclic interval. -/
theorem merge_threshold {α : Type} [LinearOrder α] (u : α) (k : ℕ)
    (x : ℕ → α) (s d : ℕ) (hd : d ≤ slots k)
    (arc : ∀ i < slots k, u ≤ x i ↔ Arc (slots k) s d i) :
    ∀ i < slots k, u ≤ (merge k).run x i ↔ Suffix (slots k) d i := by
  induction k generalizing x s d with
  | zero =>
    intro i hi
    have zi : i = 0 := by simpa [slots] using hi
    subst i
    rw [show (merge 0).run x 0 = x 0 from rfl,arc _ hi]
    simp only [slots,Arc,Nat.mod_one,Suffix] at *
    omega
  | succ k ih =>
    let h := slots k
    have hh : 0<h := slots_pos _
    change d ≤ h+h at hd
    let l : ℕ → α := fun i => min (x i) (x (i+h))
    let r : ℕ → α := fun i => max (x i) (x (i+h))
    let c := (Net.cross k).run x
    have low (j : ℕ) (hj : j<h) : c j = l j := by simp [c,Net.run,joinAt,hj,h,l]
    have high (j : ℕ) : c (j+h) = r j := by simp [c,Net.run,joinAt,h,r]
    have lh : ∀ j < h, u ≤ c j ↔ Arc h s (d-h) j := by
      intro j hj
      rw [low j hj,show l j = min (x j) (x (j+h)) from rfl,le_min_iff,
        arc j (by change j<h+h; omega),arc (j+h) (by change j+h<h+h; omega)]
      exact (split_arc h s d j hh).1
    have rh : ∀ j < h, u ≤ c (j+h) ↔ Arc h s (min d h) j := by
      intro j hj
      rw [high,show r j = max (x j) (x (j+h)) from rfl,le_max_iff,
        arc j (by change j<h+h; omega),arc (j+h) (by change j+h<h+h; omega)]
      exact (split_arc h s d j hh).2
    intro i hi
    change i<h+h at hi
    change u ≤ joinAt h ((merge k).run c) ((merge k).run (fun i => c (i+h))) i ↔
      Suffix (h+h) d i
    by_cases il : i<h
    · rw [joinAt,if_pos il,ih c s (d-h) (by change d-h≤h; omega) lh i il]
      change h ≤ i+(d-h) ↔ _
      unfold Suffix
      omega
    · have pos := ih (fun i => c (i+h)) s (min d h) (min_le_right _ _) rh (i-h)
          (by change i-h<h; omega)
      rw [joinAt,if_neg il,pos]
      change h ≤ i-h+min d h ↔ h+h ≤ i+d
      omega

/-- The ascending first half and reversed ascending second half form a single
cyclic threshold interval, including empty and full halves. -/
theorem joining_arc (h a b i : ℕ) (ha : a≤h) (hb : b≤h) (hi : i<h+h) :
    (if i<h then Suffix h a i else Suffix h b (h-1-(i-h))) ↔
      Arc (h+h) (h+a) (a+b) i := by
  simp only [Suffix,Arc]
  by_cases il : i<h
  · rw [if_pos il]
    by_cases wrap : h+h≤i+(h+a)
    · rw [Nat.mod_eq_sub_mod wrap,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [if_neg il,Nat.mod_eq_sub_mod (show h+h ≤ i+(h+a) by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem sort_threshold {α : Type} [LinearOrder α] (u : α) (k : ℕ) (x : ℕ → α) :
    ∃ d ≤ slots k, ∀ i < slots k, u ≤ (sort k).run x i ↔ Suffix (slots k) d i := by
  induction k generalizing x with
  | zero =>
    by_cases yes : u ≤ x 0
    · refine ⟨1,le_rfl,fun i hi => ?_⟩
      obtain rfl : i = 0 := by simpa [slots] using hi
      simp [sort,Net.run,slots,Suffix,yes]
    · refine ⟨0,Nat.zero_le _,fun i hi => ?_⟩
      obtain rfl : i = 0 := by simpa [slots] using hi
      simp [sort,Net.run,slots,Suffix,yes]
  | succ k ih =>
    let h := slots k
    let A := Net.half (sort k) (sort k)
    let B := (Net.reverseRight k).run (A.run x)
    obtain ⟨a,ha,la⟩ := ih x
    obtain ⟨b,hb,lb⟩ := ih (fun i => x (i+h))
    change a≤h at ha
    change b≤h at hb
    have arc (i : ℕ) (hi : i<h+h) : u ≤ B i ↔ Arc (h+h) (h+a) (a+b) i := by
      rw [←joining_arc h a b i ha hb hi]
      by_cases il : i<h
      · simpa [B,A,Net.run,joinAt,il,h] using la i il
      · have ij : i-h<h := by omega
        have jr : h-1-(i-h)<h := by omega
        have rh : ¬h-1-(i-h)+h<h := by omega
        simpa [B,A,Net.run,joinAt,il,rh,h] using lb _ jr
    refine ⟨a+b,by change a+b≤h+h; omega,?_⟩
    exact merge_threshold u (k+1) B (h+a) (a+b) (by change a+b≤h+h; omega) arc

theorem sort_order {α : Type} [LinearOrder α] (k : ℕ) (x : ℕ → α)
    {i j : ℕ} (ij : i≤j) (hj : j<slots k) : (sort k).run x i ≤ (sort k).run x j := by
  obtain ⟨d,_,cut⟩ := sort_threshold ((sort k).run x i) k x
  apply (cut j hj).mpr
  have left := (cut i (lt_of_le_of_lt ij hj)).mp le_rfl
  unfold Suffix at *
  omega

end Paper7.WordSimulation.Bitonic
#print axioms Paper7.WordSimulation.Bitonic.sort_order
#print axioms Paper7.WordSimulation.Bitonic.sort_comparators
