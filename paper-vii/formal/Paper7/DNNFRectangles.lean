import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-! A bounded-fan-in shared DNNF, with independently computed semantics
and syntactic scope. Accepting contexts can visit any occurrence of a shared
gate. Their definition does not choose a distinguished parent for that gate. -/

namespace Paper7.DNNF

variable {V : Type} [DecidableEq V] {g : ℕ}

inductive Gate (V I : Type) where
  | lit (v : V) (sign : Bool)
  | const (b : Bool)
  | branch (conj : Bool) (kids : Bool → I)

structure DAG (V : Type) (g : ℕ) where
  node (i : Fin g) : Gate V (Fin i.val)
  root : Fin g

def down (i : Fin g) (j : Fin i.val) : Fin g := ⟨j.val, lt_trans j.isLt i.isLt⟩

def Gate.sem (x : V → Bool) (rec : I → Prop) : Gate V I → Prop
  | .lit v b => x v = b
  | .const b => b = true
  | .branch true f => ∀ b, rec (f b)
  | .branch false f => ∃ b, rec (f b)

def Gate.scope (rec : I → Finset V) : Gate V I → Finset V
  | .lit v _ => {v}
  | .const _ => ∅
  | .branch _ f => rec (f false) ∪ rec (f true)

def DAG.sem (D : DAG V g) (x : V → Bool) (i : Fin g) : Prop :=
  (D.node i).sem x (fun j => D.sem x (down i j))
termination_by i.val
decreasing_by exact j.isLt

def DAG.scope (D : DAG V g) (i : Fin g) : Finset V :=
  (D.node i).scope (fun j => D.scope (down i j))
termination_by i.val
decreasing_by exact j.isLt

theorem DAG.scope_kid (D : DAG V g) {i : Fin g} {op : Bool} {f : Bool → Fin i.val}
    (hi : D.node i=.branch op f) (b : Bool) : D.scope (down i (f b)) ⊆ D.scope i := by
  rw [DAG.scope.eq_1 D i, hi]
  cases b
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

theorem DAG.congr_sem (D : DAG V g) (i : Fin g) (x y : V → Bool)
    (h : ∀ v ∈ D.scope i, x v=y v) : D.sem x i ↔ D.sem y i := by
  rw [DAG.sem.eq_1 D x i, DAG.sem.eq_1 D y i]
  cases hi : D.node i with
  | const b => rfl
  | lit v b =>
    have hv : v∈D.scope i := by rw [DAG.scope.eq_1 D i, hi]; simp [Gate.scope]
    simp [Gate.sem,h v hv]
  | branch op f =>
    have ih (b) : D.sem x (down i (f b)) ↔ D.sem y (down i (f b)) :=
      D.congr_sem (down i (f b)) x y (fun v hv => h v (D.scope_kid hi b hv))
    cases op
    · exact exists_congr ih
    · exact forall_congr' ih
termination_by i.val
decreasing_by exact (f b).isLt

/-- A usual decomposable AND: the two circuit scopes are disjoint. -/
def DAG.Decomp (D : DAG V g) : Prop :=
  ∀ (i : Fin g) (f : Bool → Fin i.val), D.node i=.branch true f →
    Disjoint (D.scope (down i (f false))) (D.scope (down i (f true)))

theorem DAG.disjoint_sibling (D : DAG V g) (hD : D.Decomp) {i : Fin g}
    {f : Bool → Fin i.val} (hi : D.node i=.branch true f) (b : Bool) :
    Disjoint (D.scope (down i (f b))) (D.scope (down i (f (!b)))) := by
  cases b
  · exact hD i f hi
  · exact (hD i f hi).symm

/-- A path through an accepting proof context. An OR edge needs no sibling;
an AND edge records a satisfied sibling. The selected terminal gate is a hole. -/
inductive Context (D : DAG V g) (x : V → Bool) : Fin g → Fin g → Prop
  | here (i) : Context D x i i
  | step {i t : Fin g} {op : Bool} {f : Bool → Fin i.val} (b : Bool)
      (hi : D.node i = .branch op f)
      (sib : op = true → D.sem x (down i (f (!b))))
      (tail : Context D x (down i (f b)) t) : Context D x i t

theorem Context.subscope {D : DAG V g} {x : V → Bool} {i t : Fin g}
    (h : Context D x i t) : D.scope t ⊆ D.scope i := by
  induction h with
  | here => exact fun _ ha => ha
  | step b hi sib tail ih => exact ih.trans (D.scope_kid hi b)

omit [DecidableEq V] in
theorem Context.graft {D : DAG V g} {x : V → Bool} {i t : Fin g}
    (h : Context D x i t) (ht : D.sem x t) : D.sem x i := by
  induction h with
  | here => exact ht
  | @step i t op f b hi sib tail ih =>
    rw [DAG.sem.eq_1 D x i, hi]
    cases op
    · exact ⟨b, ih ht⟩
    · intro a
      by_cases e : a=b
      · simpa [e] using ih ht
      · have : a=(!b) := by cases a <;> cases b <;> simp_all
        simpa [this] using sib rfl

theorem Context.transfer {D : DAG V g} (hD : D.Decomp) {x y : V → Bool} {i t : Fin g}
    (h : Context D x i t) (he : ∀ v ∉ D.scope t, x v=y v) : Context D y i t := by
  induction h with
  | here => exact .here _
  | @step i t op f b hi sib tail ih =>
    refine .step b hi (fun ho => ?_) (ih he)
    subst op
    apply (D.congr_sem _ x y ?_).mp (sib rfl)
    intro v hv
    apply he
    intro ht
    exact Finset.disjoint_left.mp (D.disjoint_sibling hD hi b) (tail.subscope ht) hv

omit [DecidableEq V] in
theorem Context.append {D : DAG V g} {x : V → Bool} {i j t : Fin g}
    (h : Context D x i j) (h' : Context D x j t) : Context D x i t := by
  induction h with
  | here => exact h'
  | step b hi sib tail ih => exact .step b hi sib (ih h')

def mix (S : Finset V) (x y : V → Bool) (v : V) := if v∈S then x v else y v

/-- Closure under recombining any left half with any right half. -/
def Rectangle (S : Finset V) (R : (V → Bool) → Prop) : Prop :=
  ∀ x y, R x → R y → R (mix S x y)

/-- If a path reaches outer and the local gate inner satisfies the input, the
result is rectangular for every intermediate carrier of the two scopes. -/
theorem context_rectangle (D : DAG V g) (hD : D.Decomp) (outer inner : Fin g)
    (S : Finset V) (hl : D.scope inner ⊆ S) (hu : S ⊆ D.scope outer) :
    Rectangle S (fun x => D.sem x inner ∧ Context D x D.root outer) := by
  intro x y hx hy
  constructor
  · exact (D.congr_sem inner x _ (fun v hv => by simp [mix,hl hv])).mp hx.1
  · exact hy.2.transfer hD (fun v hv => by have hs : v ∉ S := fun h => hv (hu h); simp [mix,hs])

end Paper7.DNNF
