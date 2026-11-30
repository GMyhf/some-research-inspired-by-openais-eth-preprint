import Paper7.CreationOrderLayer

/-! Every generator has a realizing finite word program. A single joint
layer, restricted occurrences, and every ordered schedule follow by induction. -/

namespace Paper7.CreationOrder

open FinitePrecision PromisePrecision
open TruncatedProbeMenu (Base reduce)
variable {S I : Type*}

private def realizable (old:Family S) (l:Layer S) : Order S where
  carrier := {v | ∀w,Gate old l w fun s=>reduce w (v s)}
  algebraMap_mem' := by
    intro r w
    convert Gate.constant (old:=old) (l:=l) w ((reduce w r).val:ℤ) using 1
    funext s;simp
  add_mem' := by
    intro x y hx hy w
    simpa only [Pi.add_apply,map_add] using (hx w).add (hy w)
  mul_mem' := by
    intro x y hx hy w
    simpa only [Pi.mul_apply,map_mul] using (hx w).mul (hy w)

private theorem realize {old:Family S} {A:Order S} (model:Exact old A) (l:Layer S) :
    joint A l≤realizable old l := by
  apply Algebra.adjoin_le
  intro v gen w
  rcases gen with div|sec
  · have hin := (model (l.cap+w) (fun s=>reduce (l.cap+w) (scale l.cap v s))).mpr
      ⟨scale l.cap v,div,fun _=>rfl⟩
    have legal (s:S) := (scaled_word w l.cap (v s)).1
    convert Gate.quotient (l:=l) (le_refl l.cap) hin legal using 1
    funext s;exact (scaled_word w l.cap (v s)).2.symm
  · obtain ⟨f,permit,created,rfl⟩ := sec
    have h := (model _ _).mpr created
    rcases le_total l.width w with large|small
    · simpa only [digit,map_natCast] using Gate.section_ (l:=l) large h permit
    · simpa only [digit,map_natCast] using
        (Gate.section_ (l:=l) (le_refl l.width) h permit).project small

theorem layer_exact {old:Family S} {A:Order S} (model:Exact old A) (l:Layer S) :
    Exact (Gate old l) (joint A l) := by
  intro w f
  refine ⟨sound model,?_⟩
  rintro ⟨v,hv,ev⟩
  exact funext ev ▸ realize model l hv w

def instructions (old:Family S) : List (Layer S) → Family S
  | []=>old
  | l::L=>Gate (instructions old L) l

def order (A:Order S) : List (Layer S) → Order S
  | []=>A
  | l::L=>joint (order A L) l

theorem schedule {old:Family S} {A:Order S} (model:Exact old A) (L:List (Layer S)) :
    Exact (instructions old L) (order A L) := by
  induction L with
  | nil=>exact model
  | cons l L ih=>exact layer_exact ih l

/-- The initial gate family here is the existing original arithmetic/quotient
program on the listed rows, so no availability certificate is an extra input. -/
theorem original (raw:I→S→ℤ) (history:List ℕ) (L:List (Layer S)) :
    Exact (instructions (Program raw history) L) (order (scheduleOrder raw history) L) :=
  schedule (arbitrary_promise_iff raw history) L

def universal (c a:ℕ) : Layer S := ⟨c,a,fun _=>True⟩

def only {c:ℕ} (a:ℕ) (created:S→Word c) : Layer S := ⟨c,a,fun f=>f=created⟩

theorem specified {c:ℕ} (a:ℕ) (A:Order S) (f:S→Word c) (eligible:Represents A c f) :
    joint A (only a f)=Algebra.adjoin Base (quotients a A ∪ {digit f}) := by
  have es : sections A (only a f) = {digit f} := by
    ext v
    constructor
    · rintro ⟨g,rfl',_,rfl⟩
      exact congrArg digit rfl'
    · rintro h
      exact ⟨f,rfl,eligible,h.symm⟩
  rw [joint,es];rfl

#print axioms schedule
#print axioms original
#print axioms specified

end Paper7.CreationOrder
