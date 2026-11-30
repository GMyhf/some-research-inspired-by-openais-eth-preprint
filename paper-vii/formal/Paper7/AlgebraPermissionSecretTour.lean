import Paper7.AlgebraCycleCompletion
import Mathlib.Data.Nat.Choose.Basic

/-! A hidden uniform spanning permutation against a genuine adaptive tree
of completed permission bundles. The next arc can depend on every earlier
answer. The probability bound counts actual secret cycles. -/

namespace Paper7.PermissionSecretTour

open Finset CycleCompletion
open scoped Classical BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Arc (V : Type) := {e : V×V // e.1≠e.2}

def hit (z : Spanning V) (e : Arc V) := z.val e.val.1 = e.val.2

noncomputable def extensions (F : Finset (Arc V)) : Finset (Spanning V) :=
  univ.filter (fun z => ∀ e ∈ F, hit z e)

theorem extension_bound (F : Finset (Arc V)) (room : F.card < Fintype.card V) :
    (extensions F).card ≤ (Fintype.card V-F.card-1).factorial := by
  classical
  by_cases empty : (extensions F).Nonempty
  · choose base hbase using empty
    have baseHits := (mem_filter.mp hbase).2
    let tails := F.image (fun e => e.val.1)
    have count : tails.card = F.card := card_image_of_injOn (by
      intro e he f hf same
      apply Subtype.ext
      apply Prod.ext same
      exact ((baseHits e he).symm.trans (congrArg base.val same)).trans (baseHits f hf))
    let free := tailsᶜ
    have nfree : free.card = Fintype.card V-F.card := by simp [free,card_compl,count]
    let add (z : extensions F) : Family free base.val := ⟨z.val,by
      intro x hx
      have within : x∈tails := by simpa [free] using hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp within
      exact ((mem_filter.mp z.property).2 e he).trans (baseHits e he).symm⟩
    have inj : Function.Injective add := by
      intro x y h
      exact Subtype.ext (congrArg (fun w : Family free base.val => w.val) h)
    have bound := CycleCompletion.bound free base.val (by rw [nfree];omega)
    simpa only [Fintype.card_coe,nfree] using (Fintype.card_le_of_injective add inj).trans bound
  · simp [not_nonempty_iff_eq_empty.mp empty]

inductive Query (E : Type) where
  | stop
  | read (e : E) (yes no : Query E)

def Query.depth {E : Type} : Query E → ℕ
  | .stop => 0
  | .read _ yes no => max yes.depth no.depth + 1

def fresh : Query (Arc V) → Finset (Arc V) → Prop
  | .stop,_ => True
  | .read e yes no,F => e∉F ∧ fresh yes (insert e F) ∧ fresh no F

noncomputable def successes : Query (Arc V) → Spanning V → ℕ
  | .stop,_ => 0
  | .read e yes no,z => if hit z e then successes yes z + 1 else successes no z

noncomputable def event (tree : Query (Arc V)) (F : Finset (Arc V)) (t : ℕ) :=
  (extensions F).filter (fun z=> t ≤ successes tree z)

theorem split (e : Arc V) (yes no : Query (Arc V)) (F : Finset (Arc V)) (t : ℕ) :
    (event (.read e yes no) F (t+1)).card ≤ (event yes (insert e F) t).card + (event no F (t+1)).card := by
  apply (card_le_card (show event (.read e yes no) F (t+1) ⊆ event yes (insert e F) t ∪ event no F (t+1) from ?_)).trans (card_union_le _ _)
  intro z zmem
  obtain ⟨ext,sz⟩ := mem_filter.mp zmem
  by_cases h : hit z e
  · apply mem_union_left
    apply mem_filter.mpr
    constructor
    · apply mem_filter.mpr
      exact ⟨mem_univ _,fun a ha => (mem_insert.mp ha).elim (fun eq => eq ▸ h) ((mem_filter.mp ext).2 a)⟩
    · simpa only [successes,if_pos h,Nat.add_le_add_iff_right] using sz
  · exact mem_union_right _ (mem_filter.mpr ⟨ext,by simpa only [successes,if_neg h] using sz⟩)

theorem adaptive (tree : Query (Arc V)) (b : ℕ) (depth : tree.depth ≤ b)
    (F : Finset (Arc V)) (t : ℕ) (legal : fresh tree F) (room : F.card+t < Fintype.card V) :
    (event tree F t).card ≤ b.choose t * (Fintype.card V-F.card-t-1).factorial := by
  induction tree generalizing b F t with
  | stop =>
    cases t with
    | zero => simpa [event] using extension_bound F (by omega)
    | succ t => simp [event,successes]
  | read e yes no sy sn =>
    cases t with
    | zero => simpa [event] using extension_bound F (by omega)
    | succ t =>
      cases b with
      | zero => simp [Query.depth] at depth
      | succ b =>
        have kids : yes.depth ≤ b ∧ no.depth ≤ b := by simpa [Query.depth] using depth
        have cardE := card_insert_of_notMem legal.1
        have y := sy b kids.1 (insert e F) t legal.2.1 (by rw [cardE];omega)
        have n := sn b kids.2 F (t+1) legal.2.2 room
        have same : Fintype.card V - (insert e F).card - t - 1 =
            Fintype.card V - F.card - (t+1) - 1 := by rw [cardE];omega
        rw [same] at y
        exact (split e yes no F t).trans ((Nat.add_le_add y n).trans_eq (by rw [Nat.choose_succ_succ,add_mul]))

theorem exists_secret (tree : Query (Arc V)) (b t : ℕ) (depth : tree.depth ≤ b)
    (legal : fresh tree ∅) (room : t < Fintype.card V)
    (small : b.choose t * (Fintype.card V-t-1).factorial < (Fintype.card V-1).factorial) :
    ∃ z : Spanning V, successes tree z < t := by
  have lim := adaptive tree b depth ∅ t legal (by simpa using room)
  by_contra! all
  have allSecrets : event tree ∅ t = univ := by ext z; simp [event,extensions,all]
  rw [allSecrets,card_univ,count_spanning (by omega)] at lim
  simp only [card_empty,Nat.sub_zero] at lim
  omega

#print axioms extension_bound
#print axioms adaptive
#print axioms exists_secret

end Paper7.PermissionSecretTour
