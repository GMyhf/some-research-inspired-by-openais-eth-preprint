import Paper7.AlgebraPermissionProbeTranscript

/-! Complete a real transcript on the chosen (sampled) unread copy of
each designated arc. Already-read signs, including possible false signs
on completed bundles, are kept at their physical addresses. -/

namespace Paper7.PermissionMarkedCube

open Finset PermissionBundleFrame PermissionProbeTranscript
open scoped Classical BigOperators

variable {I E O : Type} [Fintype E] [DecidableEq E] {K : ℕ} [Nonempty (Fin K)]
  (s : Frame E K) (arc : I↪E) (copy : I→Fin K)

noncomputable def rep : E→Fin K := Function.extend arc copy
  (fun e=>if h : e∉closed s then unread s e h else Classical.arbitrary _)

theorem sampled (i:I) : rep s arc copy (arc i)=copy i := arc.injective.extend_apply .. 

theorem fresh (unused : ∀i,s (arc i,copy i)=none) (e:E) (open_ : e∉closed s) :
    s (e,rep s arc copy e)=none := by
  by_cases used : ∃i,arc i=e
  · obtain ⟨i,rfl⟩ := used
    rw [sampled]
    exact unused i
  · rw [rep,Function.extend_apply' _ _ _ used,dif_pos open_]
    exact unread_spec .. 

def fill (ρ : E→Fin K) (target : E→Bool) (p : E×Fin K) : Bool :=
  (s p).getD (if p.2=ρ p.1 then target p.1 else true)

omit [Fintype E] [DecidableEq E] [Nonempty (Fin K)] in
theorem respected (ρ : E→Fin K) (target : E→Bool) : agrees s (fill s ρ target) := by
  intro p v h
  simp [fill,h]

theorem realization (secret target : E→Bool) (ok : valid s secret)
    (unused : ∀i,s (arc i,copy i)=none) (fixed : ∀e∈closed s,target e=secret e) :
    (∀e,(∀j,fill s (rep s arc copy) target (e,j)=true) ↔ target e=true) ∧
    (∀i,fill s (rep s arc copy) target (arc i,copy i)=target (arc i)) := by
  constructor
  · intro e
    by_cases full : e∈closed s
    · rw [fixed e full,←ok.2 e full]
      apply forall_congr'
      intro j
      have bit := (mem_filter.mp full).2 j
      cases h : s (e,j) with
      | none => simp [h] at bit
      | some b => simp [fill,h]
    · have blank := fresh s arc copy unused e full
      constructor
      · intro all
        simpa [fill,blank] using all (rep s arc copy e)
      · intro yes j
        have safe := ok.1 e full j
        cases h : s (e,j) with
        | none => simp [fill,h,yes]
        | some b => cases b <;> simp_all [fill]
  · intro i
    simp [fill,unused i,sampled]

theorem program (P : Program E K O) (secret : E→Bool) (positive : 0<K)
    (unused : ∀i,(online P blank secret).1 (arc i,copy i)=none) :
    let letS := (online P blank secret).1
    ∀ target : E→Bool, (∀e∈closed letS,target e=secret e) →
      let x := fill letS (rep letS arc copy) target
      inspect P blank x=online P blank secret ∧
      (∀e,(∀j,x (e,j)=true) ↔ target e=true) ∧
      (∀i,x (arc i,copy i)=target (arc i)) := by
  dsimp only
  intro target fixed
  exact ⟨(replay P blank secret _ (respected _ _ target)).2,
    realization _ arc copy secret target (valid_run P blank secret (blank_valid positive _)) unused fixed⟩

#print axioms fresh
#print axioms realization
#print axioms program

end Paper7.PermissionMarkedCube
