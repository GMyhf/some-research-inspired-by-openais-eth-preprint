import Paper7.FinitePrecisionTradeoff

/-! Exact prices on arbitrary paths, including non-layered reconvergent
computations. Each list records the actual exponent of every quotient
along one dependency path. -/

namespace Paper7.FinitePrecision

variable {ι : Type*} {side : ι→ℕ}

inductive ProfileGate (side : ι→ℕ) : List (List ℕ)→(w : ℕ)→(Box side→Word w)→Prop
  | input (w : ℕ) (i : ι) : ProfileGate side [[]] w (fun x=>((x i).val : Word w))
  | constant (w : ℕ) (z : ℤ) : ProfileGate side [[]] w (fun _=>(z : Word w))
  | add {l r w f g} : ProfileGate side l w f→ProfileGate side r w g→
      ProfileGate side (l++r) w (fun x=>f x+g x)
  | sub {l r w f g} : ProfileGate side l w f→ProfileGate side r w g→
      ProfileGate side (l++r) w (fun x=>f x-g x)
  | mul {l r w f g} : ProfileGate side l w f→ProfileGate side r w g→
      ProfileGate side (l++r) w (fun x=>f x*g x)
  | reciprocal {l w f g} : ProfileGate side l w f→(∀x,f x*g x=1)→ProfileGate side l w g
  | project {l w v f} (h : v≤w) : ProfileGate side l w f→ProfileGate side l v (fun x=>narrow h (f x))
  | divide {l w a f} : ProfileGate side l (a+w) f→(∀x,2^a∣(f x).val)→
      ProfileGate side (l.map (a::·)) w (fun x=>publicShift w a (f x))

private theorem maximum_branch {l r : List (List ℕ)} {a b : List ℕ} (ha : a∈l) (hb : b∈r) :
    ∃ s∈l++r, depthOfSchedule s=max (depthOfSchedule a) (depthOfSchedule b) := by
  rcases le_total (depthOfSchedule a) (depthOfSchedule b) with h|h
  · exact ⟨b,List.mem_append_right _ hb,(max_eq_right h).symm⟩
  · exact ⟨a,List.mem_append_left _ ha,(max_eq_left h).symm⟩

theorem maximal_weight_path {p w} {f : Box side→Word w} (hf : ProfileGate side p w f) :
    ∃ s∈p, PathGate side (depthOfSchedule s) w f := by
  induction hf with
  | input w i => exact ⟨[],by simp,PathGate.input w i⟩
  | constant w z => exact ⟨[],by simp,PathGate.constant w z⟩
  | add _ _ ih ig | sub _ _ ih ig | mul _ _ ih ig =>
    obtain ⟨s,hs,ps⟩ := ih
    obtain ⟨t,ht,pt⟩ := ig
    obtain ⟨u,hu,he⟩ := maximum_branch hs ht
    refine ⟨u,hu,?_⟩
    rw [he]
    first | exact ps.add pt | exact ps.sub pt | exact ps.mul pt
  | reciprocal _ h ih =>
    obtain ⟨s,hs,ps⟩ := ih
    exact ⟨s,hs,ps.reciprocal h⟩
  | project h _ ih =>
    obtain ⟨s,hs,ps⟩ := ih
    exact ⟨s,hs,ps.project h⟩
  | @divide l w a f _ h ih =>
    obtain ⟨s,hs,ps⟩ := ih
    exact ⟨a::s,List.mem_map_of_mem hs,ps.shift h⟩

def PathBounds (p : List (List ℕ)) (height loss peak : ℕ) :=
  ∀ s∈p,s.length≤height ∧ s.sum≤loss ∧ capPeak s≤peak

private theorem bounds_append {l r : List (List ℕ)} {d t m : ℕ}
    (hl : PathBounds l d t m) (hr : PathBounds r d t m) : PathBounds (l++r) d t m := by
  intro a h
  rcases List.mem_append.mp h with h|h
  · exact hl a h
  · exact hr a h

theorem actual_paths_of_staged {caps w} {f : Box side→Word w} (hf : Staged side caps w f) :
    ∃ p,ProfileGate side p w f ∧ PathBounds p caps.length caps.sum (capPeak caps) := by
  induction hf with
  | input caps w i => exact ⟨[[]],.input w i,fun s hs=>by simp [List.mem_singleton.mp hs,capPeak]⟩
  | constant caps w z => exact ⟨[[]],.constant w z,fun s hs=>by simp [List.mem_singleton.mp hs,capPeak]⟩
  | add _ _ ih ig | sub _ _ ih ig | mul _ _ ih ig =>
    obtain ⟨l,hl,bl⟩ := ih
    obtain ⟨r,hr,br⟩ := ig
    refine ⟨l++r,?_,bounds_append bl br⟩
    first | exact hl.add hr | exact hl.sub hr | exact hl.mul hr
  | reciprocal _ h ih =>
    obtain ⟨l,hl,bl⟩ := ih
    exact ⟨l,hl.reciprocal h,bl⟩
  | project h _ ih =>
    obtain ⟨l,hl,bl⟩ := ih
    exact ⟨l,hl.project h,bl⟩
  | carry a _ ih =>
    obtain ⟨l,hl,bl⟩ := ih
    refine ⟨l,hl,?_⟩
    intro s hs
    obtain ⟨hh,ht,hm⟩ := bl s hs
    simp only [List.length_cons,List.sum_cons,capPeak]
    exact ⟨by omega,by omega,hm.trans (le_max_right _ _)⟩
  | @divide caps a b w f hb _ h ih =>
    obtain ⟨l,hl,bl⟩ := ih
    refine ⟨_,hl.divide h,?_⟩
    intro s hs
    rcases List.mem_map.mp hs with ⟨s,hprev,rfl⟩
    obtain ⟨hh,ht,hm⟩ := bl s hprev
    simp only [List.length_cons,List.sum_cons,capPeak]
    exact ⟨by omega,Nat.add_le_add hb ht,max_le_max hb hm⟩

variable [Fintype ι] [DecidableEq ι]

/-- Joint attainment and universal optimality for arbitrary DAG dependency
paths of height at most d. No shared wire is charged twice on one path. -/
theorem sharp_path_prices {d : ℕ} (hd : 0<d) (w : ℕ) (f : Box side→Word w) :
    let ρ := precisionDepth w f
    let q := ρ/d
    let r := ρ%d
    (∃ p,ProfileGate side p w f ∧ PathBounds p d (optimalLoss d q r) (optimalPeak q r)) ∧
    ∀p t m,ProfileGate side p w f → PathBounds p d t m → optimalLoss d q r≤t ∧ optimalPeak q r≤m := by
  dsimp only
  let ρ := precisionDepth w f
  obtain ⟨hs,hh,ht,hm,_⟩ := sharp_phase_prices hd w f
  obtain ⟨p,hp,hbound⟩ := actual_paths_of_staged hs
  rw [hh,ht,hm] at hbound
  refine ⟨⟨p,hp,hbound⟩,?_⟩
  intro g t m hg hb
  obtain ⟨s,hs,gs⟩ := maximal_weight_path hg
  have hd' := (precisionDepth_le_iff _ _ _).mpr (pathGate_local gs)
  obtain ⟨hl,hδ,hp⟩ := hb s hs
  have hb' := lower_balanced_caps hd (Nat.mod_lt ρ hd) s hl (by
    rw [Nat.div_add_mod];exact hd')
  exact ⟨hb'.1.trans hδ,hb'.2.trans hp⟩

#print axioms maximal_weight_path
#print axioms actual_paths_of_staged
#print axioms sharp_path_prices

end Paper7.FinitePrecision
