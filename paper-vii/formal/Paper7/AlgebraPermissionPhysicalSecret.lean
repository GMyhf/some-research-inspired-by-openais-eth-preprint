import Paper7.AlgebraPermissionProbeTranscript
import Paper7.AlgebraCopyCuts

/-! A single ordinary input transcript, under the actual distinct-pin budget,
with few forced positives and a full subcube on its remaining arc bundles. -/

namespace Paper7.PermissionPhysicalSecret

open Finset PermissionSecretTour PermissionSecretThreshold PermissionBundleFrame PermissionProbeTranscript CycleCompletion
open scoped Classical BigOperators

variable {E V O : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] {K : ℕ}

def relabel {X Y : Type} (e : X→Y) : Query X → Query Y
  | .stop => .stop
  | .read q a b => .read (e q) (relabel e a) (relabel e b)

theorem depth {X Y : Type} (e : X→Y) (q : Query X) : (relabel e q).depth = q.depth := by
  induction q <;> simp [relabel,Query.depth, *]

variable (arcs : E ≃ Arc V)

noncomputable def law (z : Spanning V) (e : E) := decide (hit z (arcs e))

omit [Fintype V] in
theorem legal (P : Program E K O) (s : Frame E K) (F : Finset (Arc V))
    (fixed : F ⊆ (closed s).image arcs) : fresh (relabel arcs (shadow P s)) F := by
  induction P generalizing s F with
  | done _ => trivial
  | read p yes no hy hn =>
    cases old : s p with
    | some v => cases v <;> simp only [shadow,old] <;> first | exact hy s F fixed | exact hn s F fixed
    | none =>
      have missing : arcs p.1 ∉ (closed s).image arcs := by simpa using not_closed old
      by_cases last : p.1 ∈ closed (put s p true)
      · simp only [shadow,old,if_pos last,relabel,fresh]
        have ch (v : Bool) : (closed (put s p v)).image arcs = insert (arcs p.1) ((closed s).image arcs) := by
          rw [change_set s p v old,if_pos last,image_insert]
        refine ⟨fun h=>missing (fixed h),hy _ _ ?_,hn _ _ ?_⟩
        · rw [ch]; exact insert_subset_insert _ fixed
        · rw [ch]; exact fixed.trans (subset_insert ..)
      · simp only [shadow,old,if_neg last]
        apply hy
        rwa [change_set s p true old,if_neg last]

noncomputable def positives (s : Frame E K) (g : E→Bool) := (closed s).filter (fun e=>g e)

theorem pos_change (s : Frame E K) (p : E×Fin K) (v : Bool) (none_ : s p=none) (g : E→Bool) :
    (positives (put s p v) g).card = (positives s g).card +
      if p.1∈closed (put s p true) ∧ g p.1=true then 1 else 0 := by
  have new : p.1 ∉ (closed s).filter (fun e=>g e) := fun h => not_closed none_ (mem_filter.mp h).1
  unfold positives
  rw [change_set s p v none_]
  by_cases last : p.1∈closed (put s p true) <;> simp only [last,if_true,if_false,true_and,false_and,add_zero]
  cases bit : g p.1 <;> simp [filter_insert,bit,new]

omit [Fintype V] [DecidableEq V] in
theorem result (P : Program E K O) (s : Frame E K) (z : Spanning V) :
    successes (relabel arcs (shadow P s)) z + (positives s (law arcs z)).card =
      (positives (online P s (law arcs z)).1 (law arcs z)).card := by
  induction P generalizing s with
  | done _ => simp [shadow,online,relabel,successes]
  | read p yes no hy hn =>
    cases old : s p with
    | some v => cases v <;> simp only [shadow,online,old] <;> first | exact hy _ | exact hn _
    | none =>
      by_cases last : p.1∈closed (put s p true)
      · simp only [shadow,online,old,response,if_pos last,relabel,successes]
        by_cases b : hit z (arcs p.1)
        · have true_ : law arcs z p.1=true := by simp [law,b]
          simp only [if_pos b,true_,if_true]
          rw [←hy (put s p true),pos_change s p true old]
          simp only [last,true_,true_and,if_true];omega
        · have false_ : law arcs z p.1=false := by simp [law,b]
          simp only [if_neg b,false_,Bool.false_eq_true,if_false]
          rw [←hn (put s p false),pos_change s p false old]
          simp [last,false_]
      · simp only [shadow,online,old,response,if_neg last,if_true]
        rw [←hy (put s p true),pos_change s p true old]
        simp [last]

omit [DecidableEq E] in
theorem empty_closed (positive : 0<K) : closed (blank : Frame E K) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e h
  have := (mem_filter.mp h).2 (⟨0,positive⟩ : Fin K)
  simp [blank] at this

theorem many_inputs (P : Program E K O) (positive : 0<K) (many : 4≤Fintype.card V)
    (reads : ∀ x, scale*(domain (inspect P blank x).1).card ≤ Fintype.card V*(Fintype.card V-1)*K) :
    ∃ z : Spanning V, let g := law arcs z
      let hist := online P blank g
      (positives hist.1 g).card < threshold (Fintype.card V) ∧ valid hist.1 g ∧
      (∀ target : E→Bool, inspect P blank (cube hist.1 target) = hist ∧
        ∀ e ∉ closed hist.1, (∀ i, cube hist.1 target (e,i)=true) ↔ target e=true) := by
  let n := Fintype.card V
  let B := n*(n-1)/scale
  have scale_pos : 0<scale := by decide
  have cap (x : E×Fin K→Bool) : (closed (inspect P blank x).1).card ≤ B := by
    apply (Nat.le_div_iff_mul_le scale_pos).mpr
    have lim := (Nat.mul_le_mul_left scale (full_count (inspect P blank x).1)).trans (reads x)
    rw [←Nat.mul_assoc,Nat.mul_comm scale] at lim
    exact Nat.le_of_mul_le_mul_right lim positive
  have bd := max_depth P blank B (fun x _ => cap x)
  rw [empty_closed positive,card_empty,add_zero] at bd
  have bits : scale * (relabel arcs (shadow P blank)).depth ≤ n*(n-1) := by
    rw [depth,Nat.mul_comm]
    exact (Nat.mul_le_mul_right scale bd).trans (Nat.div_mul_le_self ..)
  obtain ⟨z,hz⟩ := hidden (relabel arcs (shadow P blank)) many (legal arcs P blank ∅ (empty_subset _)) bits
  refine ⟨z,?_,valid_run P blank _ (blank_valid positive _),subcube P _ positive⟩
  have h := result arcs P blank z
  simp only [positives,empty_closed positive,filter_empty,card_empty,add_zero] at h
  exact h ▸ hz

def physical (N : ℕ) : CopyCuts.Edge N ≃ Arc (Fin N) where
  toFun e := ⟨e.val,of_decide_eq_true e.property⟩
  invFun e := ⟨e.val,decide_eq_true e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem ordinary {N : ℕ} (P : Program (CopyCuts.Edge N) K O) (positive : 0<K) (many : 4≤N)
    (reads : ∀ x, scale*(domain (inspect P blank x).1).card ≤ N*(N-1)*K) :
    ∃ z : Spanning (Fin N), let g := law (physical N) z
      let hist := online P blank g
      (positives hist.1 g).card < threshold N ∧ valid hist.1 g ∧
      (∀ target : CopyCuts.Edge N→Bool, inspect P blank (cube hist.1 target) = hist ∧
        ∀ e ∉ closed hist.1, (∀ i, cube hist.1 target (e,i)=true) ↔ target e=true) := by
  simpa only [Fintype.card_fin] using many_inputs (physical N) P positive (by simpa using many)
    (fun x => by simpa using reads x)

#print axioms legal
#print axioms result
#print axioms many_inputs
#print axioms ordinary

end Paper7.PermissionPhysicalSecret
