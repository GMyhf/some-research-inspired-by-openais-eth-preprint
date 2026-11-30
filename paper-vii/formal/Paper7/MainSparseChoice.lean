import Paper7.MainSparseBranch
import Mathlib.Tactic.Linarith

/-! The actual width-first, largest-heart branching choice. The candidate
list enumerates only subsets of clauses already present. Failure to find a
violation bounds every literal occurrence count in a leaf. -/

namespace Paper7.MainSparse
open scoped BigOperators

variable {V:Type} [DecidableEq V]

def degree (F:Form V) (c:ℕ) (H:Cl V) := (selected F c H).card

def violation (F:Form V) (M c:ℕ) (H:Cl V) : Prop :=
  H.Nonempty ∧ H.card<c ∧ M^(c-H.card)≤degree F c H
instance (F:Form V) (M c:ℕ) (H:Cl V) : Decidable (violation F M c H) := by unfold violation; infer_instance

abbrev Candidate (V:Type) := ℕ×Cl V

def candidates (F:Form V) (M:ℕ) : Finset (Candidate V) :=
  (F.biUnion (fun C => C.powerset.image (fun H => (C.card,H)))).filter (fun p => violation F M p.1 p.2)

theorem candidate_iff (F:Form V) {M:ℕ} (m:0<M) (p:Candidate V) : p∈candidates F M ↔ violation F M p.1 p.2 := by
  constructor
  · exact fun z => (Finset.mem_filter.mp z).2
  · intro yes
    have positive : 0<degree F p.1 p.2 := (pow_pos m _).trans_le yes.2.2
    obtain ⟨C,hC⟩ := Finset.card_pos.mp positive
    obtain ⟨hF,hsize,sub⟩ := Finset.mem_filter.mp hC
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨C,hF,Finset.mem_image.mpr
      ⟨p.2,Finset.mem_powerset.mpr sub,Prod.ext hsize rfl⟩⟩,yes⟩

def before (p q:Candidate V) : Prop := p.1<q.1 ∨ p.1=q.1 ∧ q.2.card≤p.2.card
instance (p q:Candidate V) : Decidable (before p q) := by unfold before; infer_instance

omit [DecidableEq V] in
theorem before_total (p q:Candidate V) : before p q ∨ before q p := by unfold before; omega

omit [DecidableEq V] in
theorem before_trans {a b c:Candidate V} (left:before a b) (right:before b c) : before a c := by
  unfold before at *
  omega

def best : List (Candidate V)→Option (Candidate V)
  | [] => none
  | p::ps => match best ps with
    | none => some p
    | some q => if before p q then some p else some q

omit [DecidableEq V] in
theorem best_none (ps:List (Candidate V)) : best ps=none ↔ ps=[] := by
  cases ps with
  | nil => simp [best]
  | cons p ps => simp only [best]; cases best ps <;> simp; split <;> simp

omit [DecidableEq V] in
theorem best_spec (ps:List (Candidate V)) (q:Candidate V) (hit:best ps=some q) :
    q∈ps ∧ ∀p∈ps,before q p := by
  induction ps generalizing q with
  | nil => simp [best] at hit
  | cons a ps ih =>
    cases h:best ps with
    | none =>
      obtain rfl := (best_none ps).mp h
      simp only [best,List.not_mem_nil,List.mem_cons,or_false] at hit ⊢
      cases hit
      simp [before]
    | some b =>
      obtain ⟨mem,first⟩ := ih b h
      by_cases earlier:before a b
      · have eq : a=q := by simpa [best,h,earlier] using hit
        subst q
        exact ⟨List.mem_cons_self,fun p hp => (List.mem_cons.mp hp).elim
          (fun eq => eq ▸ (by simp [before])) (fun z => before_trans earlier (first p z))⟩
      · have eq : b=q := by simpa [best,h,earlier] using hit
        subst q
        exact ⟨List.mem_cons_of_mem _ mem,fun p hp => (List.mem_cons.mp hp).elim
          (fun eq => eq ▸ (before_total a b).resolve_left earlier) (first p)⟩

noncomputable def pick (F:Form V) (M:ℕ) := best (candidates F M).toList

structure Optimal (F:Form V) (M:ℕ) (p:Candidate V) : Prop where
  valid : violation F M p.1 p.2
  first : ∀q:Candidate V,violation F M q.1 q.2→before p q

theorem pick_optimal (F:Form V) {M:ℕ} (m:0<M) (p:Candidate V) (found:pick F M=some p) :
    Optimal F M p := by
  obtain ⟨hit,order⟩ := best_spec _ p found
  exact ⟨(candidate_iff F m p).1 (Finset.mem_toList.mp hit),fun q bad =>
    order q (Finset.mem_toList.mpr ((candidate_iff F m q).2 bad))⟩

theorem no_violation (F:Form V) {M:ℕ} (m:0<M) (stop:pick F M=none) (c:ℕ) (H:Cl V) : ¬ violation F M c H := by
  intro yes
  have nil := (best_none _).mp stop
  have mem := Finset.mem_toList.mpr ((candidate_iff F m (c,H)).2 yes)
  rw [nil] at mem
  exact List.not_mem_nil mem

def occurrence (F:Form V) (l:Lit V) := (F.filter (fun C => l∈C)).card

theorem singleton_degree (F:Form V) (l:Lit V) : degree F 1 {l}≤1 := by
  have sub : selected F 1 {l} ⊆ {{l}} := by
    intro C hC
    obtain ⟨_,size,inc⟩ := Finset.mem_filter.mp hC
    exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le inc (by simp [size])).symm
  simpa using Finset.card_le_card sub

theorem leaf_literal (F:Form V) (k M:ℕ) (m:0<M) (width:∀C∈F,C.card≤k)
    (stop:pick F M=none) (l:Lit V) : occurrence F l≤∑i∈Finset.range k,M^i := by
  let relevant := F.filter (fun C => l∈C)
  have maps (C:Cl V) (h:C∈relevant) : C.card-1∈Finset.range k := by
    have pos := Finset.card_pos.mpr ⟨l,(Finset.mem_filter.mp h).2⟩
    have w := width C (Finset.mem_filter.mp h).1
    exact Finset.mem_range.mpr (by omega)
  have fiber (i:ℕ) :
      relevant.filter (fun C => C.card-1=i)=selected F (i+1) {l} := by
    ext C
    simp only [relevant,selected,Finset.mem_filter,Finset.singleton_subset_iff]
    constructor
    · rintro ⟨⟨inF,lc⟩,size⟩
      have pos := Finset.card_pos.mpr ⟨l,lc⟩
      exact ⟨inF,by omega,lc⟩
    · rintro ⟨inF,size,lc⟩
      exact ⟨⟨inF,lc⟩,by omega⟩
  calc
    _ = ∑i∈Finset.range k,(relevant.filter (fun C => C.card-1=i)).card := by
      simpa [occurrence,relevant] using
        (Finset.sum_fiberwise_of_maps_to (g := fun C:Cl V => C.card-1) maps (fun _ => (1:ℕ))).symm
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by
      rw [fiber]
      by_cases zero:i=0
      · subst i; simpa [degree] using singleton_degree F l
      · have no := no_violation F m stop (i+1) {l}
        by_contra! high
        apply no
        exact ⟨Finset.singleton_nonempty l,by simp; omega,by simpa [degree] using high.le⟩)

theorem geometric_leaf (M k:ℕ) (m:2≤M) (k0:0<k) :
    (∑i∈Finset.range k,M^i)≤2*M^(k-1) := by
  induction k with
  | zero => omega
  | succ j ih =>
    by_cases z:j=0
    · simp [z]
    · have prev := ih (by omega)
      have ex : j=j-1+1 := by omega
      have pay : 2*M^(j-1)≤M^j := by
        calc
          _ ≤ M*M^(j-1) := Nat.mul_le_mul_right _ m
          _ = M^j := by conv_rhs => rw [ex,pow_succ']
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel]
      omega

theorem leaf_variable (F:Form V) (k M:ℕ) (m:2≤M) (k0:0<k) (width:∀C∈F,C.card≤k)
    (stop:pick F M=none) (v:V) :
    occurrence F (v,false)+occurrence F (v,true)≤4*M^(k-1) := by
  have each (b:Bool) := (leaf_literal F k M (by omega) width stop (v,b)).trans (geometric_leaf M k m k0)
  have p := each false
  have q := each true
  omega

end Paper7.MainSparse

#print axioms Paper7.MainSparse.pick_optimal
#print axioms Paper7.MainSparse.leaf_variable
