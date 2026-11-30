import Paper7.NormalBarrierEdgeCount
import Paper7.NormalBarrierPinPeak

/-! A complete partial pin is a ternary vector. Its feasible assignments
and all-ones maximum are derived from the pin itself. The integer graph
score has the correct strict-threshold label after summing EVERY
extension to any such pin. -/

noncomputable section
namespace Paper7.NormalBarrier.Peak
open scoped BigOperators
open DNNF Crossing
variable {V:Type} [LinearOrder V] [Fintype V]

def free (P:V→Option Bool) : Finset V := Finset.univ.filter (fun i => P i=none)
def maximum (P:V→Option Bool) : Finset V := Finset.univ.filter (fun i => P i≠some false)
def allowed (P:V→Option Bool) (U:Finset V) := ∀i b,P i=some b→decide (i∈U)=b
def accepts (G:Graph V) (U:Finset V) := G.pos (fun i => decide (i∈U))

omit [LinearOrder V] in
theorem free_sub (P:V→Option Bool) : free P⊆maximum P := by
  intro i h; simp only [free,Finset.mem_filter,Finset.mem_univ,true_and] at h
  simp [maximum,h]

theorem legal_sets (P:V→Option Bool) (U:Finset V) :
    allowed P U ↔ U⊆maximum P ∧ maximum P\U⊆free P := by
  constructor
  · intro ok
    constructor
    · intro i hi; simp only [maximum,Finset.mem_filter,Finset.mem_univ,true_and]
      intro h; simpa [hi] using ok i false h
    · intro i hi; obtain ⟨top,out⟩ := Finset.mem_sdiff.mp hi
      have h := (Finset.mem_filter.mp top).2
      cases val:P i with
      | none => simp [free,val]
      | some b =>
        cases b with
        | false => exact (h val).elim
        | true => have bad := ok i true val; simp [out] at bad
  · rintro ⟨inc,rest⟩ i b eq
    cases b with
    | false =>
      by_cases yes:i∈U
      · exact ((Finset.mem_filter.mp (inc yes)).2 eq).elim
      · simp [yes]
    | true =>
      by_contra! no
      have top : i∈maximum P := by simp [maximum,eq]
      have outside : i∉U := by simpa using no
      have key := (Finset.mem_filter.mp (rest (Finset.mem_sdiff.mpr ⟨top,outside⟩))).2
      simp [eq] at key

theorem maximal_allowed (P:V→Option Bool) : allowed P (maximum P) := (legal_sets P _).mpr (by simp)

theorem extend_iff (G:Graph V) (P:V→Option Bool) :
    (∃U,allowed P U ∧ accepts G U) ↔ accepts G (maximum P) := by
  constructor
  · rintro ⟨U,ok,yes⟩ v z adj
    have h := yes v z adj
    simp only [decide_eq_true_eq] at h ⊢
    exact h.imp (fun hv => ((legal_sets P U).mp ok).1 hv) (fun hv => ((legal_sets P U).mp ok).1 hv)
  · intro yes; exact ⟨_,maximal_allowed P,yes⟩

def bad (G:Graph V) (U:Finset V) := (graphEdges G).filter (fun p => p.1∉U ∧ p.2∉U)

theorem bad_count (G:Graph V) (U:Finset V) :
    hits G (fun i => decide (i∉U))=(bad G U).card := by
  rw [hits,bad,Finset.card_filter]
  apply Finset.sum_congr rfl; intro p _
  by_cases a:p.1∈U <;> by_cases b:p.2∈U <;> simp [digit,a,b]

theorem covers_iff (G:Graph V) (U:Finset V) : accepts G U ↔ (bad G U).card=0 := by
  rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro cover p hp
    obtain ⟨edge,a,b⟩ := Finset.mem_filter.mp hp
    have some := cover p.1 p.2 (Finset.mem_filter.mp edge).2.2
    simp [a,b] at some
  · intro none i j e
    simp only [decide_eq_true_eq]
    by_contra! failed
    have ne : i≠j := by rintro rfl; exact G.loopless _ e
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact none (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,e⟩,failed⟩)
    · exact none (j,i) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt,G.symm e⟩,failed.2,failed.1⟩)

def base (G:Graph V) := 16*Fintype.card V*((graphEdges G).card+1)
def signScore (G:Graph V) (U:Finset V) : ℝ := 1-2*((bad G U).card:ℝ)
def integerValue (G:Graph V) (U:Finset V) : ℤ := (base G:ℤ)^U.card*(1-2*((bad G U).card:ℤ))

theorem score_bound (G:Graph V) (U:Finset V) : |signScore G U|≤2*((graphEdges G).card:ℝ)+1 := by
  have bound : ((bad G U).card:ℝ)≤((graphEdges G).card:ℝ) := by exact_mod_cast Finset.card_filter_le _ _
  apply abs_le.mpr; dsimp [signScore]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (bad G U).card]

theorem score_gap (G:Graph V) (U:Finset V) : 1≤|signScore G U| := by
  by_cases zero:(bad G U).card=0
  · simp [signScore,zero]
  · have one : (1:ℝ)≤(bad G U).card := by exact_mod_cast Nat.pos_of_ne_zero zero
    dsimp [signScore]; rw [abs_of_nonpos (by linarith)]; linarith

theorem score_label (G:Graph V) (U:Finset V) : 0<signScore G U ↔ accepts G U := by
  rw [covers_iff]
  by_cases zero:(bad G U).card=0
  · simp [signScore,zero]
  · have one : (1:ℝ)≤(bad G U).card := by exact_mod_cast Nat.pos_of_ne_zero zero
    simp only [zero,iff_false,not_lt,signScore]; linarith

def legalInputs (P:V→Option Bool) : Finset (Finset V) := by
  classical exact Finset.univ.filter (fun U:Finset V => allowed P U)

theorem legal_image (P:V→Option Bool) :
    legalInputs P=(free P).powerset.image (fun W => maximum P\W) := by
  ext U
  simp only [legalInputs,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Finset.mem_powerset,legal_sets]
  constructor
  · rintro ⟨inc,rest⟩; exact ⟨maximum P\U,rest,Finset.sdiff_sdiff_eq_self inc⟩
  · rintro ⟨W,freeOf,rfl⟩
    exact ⟨Finset.sdiff_subset,by rwa [Finset.sdiff_sdiff_eq_self (freeOf.trans (free_sub P))]⟩

theorem partial_threshold [Nonempty V] (G:Graph V) (P:V→Option Bool) :
    0<(∑U∈legalInputs P,integerValue G U) ↔ ∃U,allowed P U ∧ accepts G U := by
  classical
  let w := Fintype.card V
  let m := (graphEdges G).card
  have wp : 0<(w:ℝ) := by dsimp [w]; positivity
  have eqB : (base G:ℝ)=16*(w:ℝ)*((m:ℝ)+1) := by simp [base,w,m]
  have bp : 0<(base G:ℝ) := by rw [eqB]; positivity
  have lp : (w:ℝ)≤base G := by rw [eqB]; nlinarith [mul_nonneg wp.le (Nat.cast_nonneg (α := ℝ) m)]
  have strict : (2*(m:ℝ)+1)*(2*(w:ℝ)/(base G:ℝ))<1 := by
    rw [←mul_div_assoc]; apply (div_lt_one bp).mpr; rw [eqB]
    nlinarith [mul_nonneg wp.le (Nat.cast_nonneg (α := ℝ) m)]
  have main := pin_sign (maximum P) (free P) (free_sub P) w (Finset.card_le_univ _) (base G:ℝ)
    (2*(m:ℝ)+1) bp lp (by positivity) strict (signScore G) (score_bound G) (score_gap G _)
  have sum_eq : ((∑U∈legalInputs P,integerValue G U:ℤ):ℝ)=pinned (maximum P) (free P) (base G:ℝ) (signScore G) := by
    rw [legal_image,Finset.sum_image]
    · simp [integerValue,pinned,signScore]
    · intro A ha B hb eq
      have f := congrArg (fun x:Finset V => maximum P\x) eq
      simpa [Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp ha).trans (free_sub P)),
        Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp hb).trans (free_sub P))] using f
  rw [←sum_eq,score_label] at main
  rw [extend_iff]; exact_mod_cast main

end Paper7.NormalBarrier.Peak

#print axioms Paper7.NormalBarrier.Peak.partial_threshold
