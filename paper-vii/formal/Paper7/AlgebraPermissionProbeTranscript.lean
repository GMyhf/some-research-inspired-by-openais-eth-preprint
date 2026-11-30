import Paper7.AlgebraPermissionBundleFrame

/-! Compress the actual deterministic sign reads to completed-bundle queries.
The return value can contain arbitrary transcript-dependent layouts. -/

namespace Paper7.PermissionProbeTranscript

open Finset PermissionBundleFrame PermissionSecretTour
open scoped Classical BigOperators

variable {E O : Type} [Fintype E] [DecidableEq E] {K : ℕ}

inductive Probe (I O : Type) where
  | done (output : O)
  | read (i : I) (yes no : Probe I O)

abbrev Program (E : Type) (K : ℕ) (O : Type) := Probe (E×Fin K) O

def inspect : Program E K O → Frame E K → (E×Fin K → Bool) → Frame E K × O
  | .done a,s,_ => (s,a)
  | .read p yes no,s,x => if x p then inspect yes (put s p true) x else inspect no (put s p false) x

noncomputable def online : Program E K O → Frame E K → (E→Bool) → Frame E K × O
  | .done a,s,_ => (s,a)
  | .read p yes no,s,secret =>
    match s p with
    | some true => online yes s secret
    | some false => online no s secret
    | none => if response s p secret then online yes (put s p true) secret else online no (put s p false) secret

noncomputable def shadow : Program E K O → Frame E K → Query E
  | .done _,_ => .stop
  | .read p yes no,s =>
    match s p with
    | some true => shadow yes s
    | some false => shadow no s
    | none => if p.1∈closed (put s p true)
              then .read p.1 (shadow yes (put s p true)) (shadow no (put s p false))
              else shadow yes (put s p true)

omit [Fintype E] in
theorem put_known {s : Frame E K} {p : E×Fin K} {v : Bool} (h : s p=some v) : put s p v=s := by
  rw [put,←h,Function.update_eq_self]

theorem replay (prog : Program E K O) (s : Frame E K) (secret : E→Bool) (x : E×Fin K→Bool)
    (ok : agrees (online prog s secret).1 x) :
    agrees s x ∧ inspect prog s x = online prog s secret := by
  induction prog generalizing s with
  | done a => exact ⟨ok,rfl⟩
  | read p yes no hy hn =>
    cases old : s p with
    | some v =>
      cases v with
      | true =>
        simp only [online,old] at ok ⊢
        have a := hy s ok
        simpa only [inspect,a.1 p true old,if_true,put_known old] using a
      | false =>
        simp only [online,old] at ok ⊢
        have a := hn s ok
        simpa only [inspect,a.1 p false old,Bool.false_eq_true,if_false,put_known old] using a
    | none =>
      cases ans : response s p secret with
      | true =>
        simp only [online,old,ans,if_true] at ok ⊢
        have a := hy _ ok
        have h := compatible_update old a.1
        exact ⟨h.1,by simpa only [inspect,h.2,if_true] using a.2⟩
      | false =>
        simp only [online,old,ans,Bool.false_eq_true,if_false] at ok ⊢
        have a := hn _ ok
        have h := compatible_update old a.1
        exact ⟨h.1,by simpa only [inspect,h.2,Bool.false_eq_true,if_false] using a.2⟩

theorem valid_run (prog : Program E K O) (s : Frame E K) (secret : E→Bool) (ok : valid s secret) :
    valid (online prog s secret).1 secret := by
  induction prog generalizing s with
  | done _ => exact ok
  | read p yes no hy hn =>
    cases old : s p with
    | some v => cases v <;> simp only [online,old] <;> first | exact hy s ok | exact hn s ok
    | none =>
      have h := preserves secret ok p old
      cases ans : response s p secret <;> simp only [online,old,ans,Bool.false_eq_true,if_false,if_true] at * 
      · exact hn _ h
      · exact hy _ h

theorem subcube (prog : Program E K O) (secret : E→Bool) (positive : 0<K) :
    let z := online prog blank secret
    ∀ target : E→Bool, inspect prog blank (cube z.1 target) = z ∧
      ∀ e ∉ closed z.1, (∀ i, cube z.1 target (e,i)=true) ↔ target e=true := by
  dsimp only
  intro target
  exact ⟨(replay prog blank secret _ (cube_agrees _ target)).2,fun e h =>
    open_value _ (valid_run prog blank secret (blank_valid positive secret)) target e h⟩

omit [DecidableEq E] in
theorem not_closed {s : Frame E K} {p : E×Fin K} (unused : s p=none) : p.1∉closed s := by
  intro h
  have o := (mem_filter.mp h).2 p.2
  simp [unused] at o

theorem max_depth (prog : Program E K O) (s : Frame E K) (B : ℕ)
    (limit : ∀ x, agrees s x → (closed (inspect prog s x).1).card ≤ B) :
    (shadow prog s).depth + (closed s).card ≤ B := by
  induction prog generalizing s with
  | done _ => simpa [shadow,Query.depth,inspect] using limit _ (canonical s)
  | read p yes no hy hn =>
    cases old : s p with
    | some v =>
      cases v with
      | true =>
        simp only [shadow,old]
        apply hy
        intro x hx
        simpa only [inspect,hx p true old,if_true,put_known old] using limit x hx
      | false =>
        simp only [shadow,old]
        apply hn
        intro x hx
        simpa only [inspect,hx p false old,Bool.false_eq_true,if_false,put_known old] using limit x hx
    | none =>
      have a := hy (put s p true) (by
        intro x hx
        have h := compatible_update old hx
        simpa only [inspect,h.2,if_true] using limit x h.1)
      have b := hn (put s p false) (by
        intro x hx
        have h := compatible_update old hx
        simpa only [inspect,h.2,Bool.false_eq_true,if_false] using limit x h.1)
      by_cases last : p.1∈closed (put s p true)
      · simp only [shadow,old,if_pos last,Query.depth]
        rw [change_set s p true old,if_pos last,card_insert_of_notMem (not_closed old)] at a
        rw [change_set s p false old,if_pos last,card_insert_of_notMem (not_closed old)] at b
        omega
      · simp only [shadow,old,if_neg last]
        rw [change_set s p true old,if_neg last] at a
        exact a

#print axioms replay
#print axioms subcube
#print axioms max_depth

end Paper7.PermissionProbeTranscript
