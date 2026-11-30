import Paper7.AlgebraPermissionSecretThreshold

/-! Partial assignments of the genuine individual signs. Every incomplete
bundle can still be set independently by one unread sign. -/

namespace Paper7.PermissionBundleFrame

open Finset
open scoped Classical BigOperators

variable {E : Type} [Fintype E] [DecidableEq E] {K : ℕ}
abbrev Frame (E : Type) (K : ℕ) := E×Fin K → Option Bool

def blank : Frame E K := fun _ => none

def put (s : Frame E K) (p : E×Fin K) (v : Bool) : Frame E K := Function.update s p (some v)

def agrees (s : Frame E K) (x : E×Fin K → Bool) : Prop := ∀ p v, s p=some v → x p=v

def domain (s : Frame E K) := univ.filter (fun p => (s p).isSome)
def closed (s : Frame E K) := univ.filter (fun e => ∀ i, (s (e,i)).isSome)

omit [Fintype E] in
theorem compatible_update {s : Frame E K} {p : E×Fin K} {v : Bool} (unused : s p=none)
    {x : E×Fin K→Bool} (ok : agrees (put s p v) x) : agrees s x ∧ x p=v := by
  refine ⟨fun u z hz => ?_,ok p v (by simp [put])⟩
  have ne : u ≠ p := by rintro rfl; simp [unused] at hz
  exact ok u z (by simpa [put,ne] using hz)

omit [Fintype E] [DecidableEq E] in
theorem canonical (s : Frame E K) : agrees s (fun p => (s p).getD true) := by
  intro p v h
  simp [h]

omit [DecidableEq E] in
theorem full_count (s : Frame E K) : (closed s).card * K ≤ (domain s).card := by
  have sub : (closed s) ×ˢ (univ : Finset (Fin K)) ⊆ domain s := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_product.mp hu).1).2 u.2⟩
  simpa only [card_product,card_univ,Fintype.card_fin] using card_le_card sub

theorem other (s : Frame E K) (p : E×Fin K) (v : Bool) (e : E) (ne : e ≠ p.1) :
    e∈closed (put s p v) ↔ e∈closed s := by
  simp only [closed,mem_filter,mem_univ,true_and]
  apply forall_congr'
  intro i
  have diff : (e,i) ≠ p := fun h => ne (congrArg Prod.fst h)
  simp [put,diff]

theorem insensitive (s : Frame E K) (p : E×Fin K) (v : Bool) :
    closed (put s p v) = closed (put s p true) := by
  ext e
  simp only [closed,mem_filter,mem_univ,true_and]
  apply forall_congr'
  intro i
  by_cases h : (e,i)=p
  · rw [h]; simp [put]
  · simp [put,h]

theorem change_set (s : Frame E K) (p : E×Fin K) (v : Bool) (unused : s p=none) :
    closed (put s p v) = if p.1∈closed (put s p true) then insert p.1 (closed s) else closed s := by
  have np : p.1∉closed s := by
    intro h
    have bad := (mem_filter.mp h).2 p.2
    simp [unused] at bad
  ext e
  by_cases h : e=p.1
  · subst e
    rw [insensitive]
    split <;> simp_all
  · split <;> simp [h,other s p v e h]

def valid (s : Frame E K) (secret : E→Bool) : Prop :=
  (∀ e, e∉closed s → ∀ i, s (e,i) ≠ some false) ∧
  (∀ e, e∈closed s → ((∀ i, s (e,i)=some true) ↔ secret e=true))

omit [DecidableEq E] in
theorem blank_valid (positive : 0<K) (secret : E→Bool) : valid (blank : Frame E K) secret := by
  have i : Fin K := ⟨0,positive⟩
  have none (e : E) : e∉closed (blank : Frame E K) := by
    intro h
    have := (mem_filter.mp h).2 i
    simp [blank] at this
  exact ⟨fun _ _ _ => by simp [blank], fun e h => (none e h).elim⟩

noncomputable def response (s : Frame E K) (p : E×Fin K) (secret : E→Bool) :=
  if p.1 ∈ closed (put s p true) then secret p.1 else true

theorem preserves {s : Frame E K} (secret : E→Bool) (ok : valid s secret) (p : E×Fin K)
    (unused : s p=none) : valid (put s p (response s p secret)) secret := by
  let v := response s p secret
  change valid (put s p v) secret
  have np : p.1∉closed s := by
    intro h
    have bad := (mem_filter.mp h).2 p.2
    simp [unused] at bad
  constructor
  · intro e incomplete i
    by_cases diff : e ≠ p.1
    · have ne : (e,i) ≠ p := fun h => diff (congrArg Prod.fst h)
      rw [put,Function.update_of_ne ne]
      exact ok.1 e (fun h => incomplete ((other s p v e diff).mpr h)) i
    · have same := not_ne_iff.mp diff
      subst e
      have last : p.1 ∉ closed (put s p true) := by simpa only [insensitive s p v] using incomplete
      have ans : v=true := if_neg last
      by_cases eq : (p.1,i)=p
      · rw [eq]; simp [put,ans]
      · simpa [put,eq] using ok.1 p.1 np i
  · intro e complete
    by_cases diff : e ≠ p.1
    · have orig := (other s p v e diff).mp complete
      apply Iff.trans _ (ok.2 e orig)
      apply forall_congr'
      intro i
      have ne : (e,i) ≠ p := fun h => diff (congrArg Prod.fst h)
      simp [put,ne]
    · have same := not_ne_iff.mp diff
      subst e
      have last : p.1 ∈ closed (put s p true) := by simpa only [insensitive s p v] using complete
      have ans : v=secret p.1 := if_pos last
      constructor
      · intro all
        simpa only [Prod.eta,put,Function.update_self,Option.some.injEq,←ans] using all p.2
      · intro bit i
        by_cases eq : (p.1,i)=p
        · rw [eq]; simp [put,ans.trans bit]
        · have old : (s (p.1,i)).isSome := by
            simpa [put,eq] using (mem_filter.mp complete).2 i
          have safe := ok.1 p.1 np i
          cases h : s (p.1,i) with
          | none => simp [h] at old
          | some b => cases b <;> simp_all [put]

omit [DecidableEq E] in
private theorem some_unread (s : Frame E K) (e : E) (h : e∉closed s) : ∃ i, s (e,i)=none := by
  by_contra! all
  exact h (mem_filter.mpr ⟨mem_univ _,fun i => Option.isSome_iff_ne_none.mpr (all i)⟩)

noncomputable def unread (s : Frame E K) (e : E) (h : e∉closed s) : Fin K :=
  (some_unread s e h).choose

omit [DecidableEq E] in
theorem unread_spec (s : Frame E K) (e : E) (h : e∉closed s) : s (e,unread s e h)=none :=
  (some_unread s e h).choose_spec

noncomputable def cube (s : Frame E K) (target : E→Bool) (p : E×Fin K) : Bool :=
  (s p).getD (if h : p.1∉closed s then if p.2=unread s p.1 h then target p.1 else true else true)

theorem cube_agrees (s : Frame E K) (target : E→Bool) : agrees s (cube s target) := by
  intro p v h
  simp [cube,h]

theorem open_value (s : Frame E K) {secret : E→Bool} (ok : valid s secret)
    (target : E→Bool) (e : E) (h : e∉closed s) :
    (∀ i, cube s target (e,i)=true) ↔ target e=true := by
  constructor
  · intro all
    simpa [cube,h,unread_spec] using all (unread s e h)
  · intro one i
    have safe := ok.1 e h i
    cases hs : s (e,i) with
    | none => simp [cube,hs,h,one]
    | some v => cases v <;> simp_all [cube]

#print axioms full_count
#print axioms preserves
#print axioms cube_agrees
#print axioms open_value

end Paper7.PermissionBundleFrame
