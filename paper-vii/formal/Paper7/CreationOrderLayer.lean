import Paper7.FinitePrecisionPromiseTerminal

/-! Original creation-time section and exact-division instructions in the same
parallel layer. Both consume only previously available computations. -/

namespace Paper7.CreationOrder

open FinitePrecision PromisePrecision
open TruncatedProbeMenu (Base reduce)

variable {S : Type*}
abbrev Order (S : Type*) := Subalgebra Base (S→Base)
abbrev Family (S : Type*) := (w:ℕ) → (S→Word w) → Prop

structure Layer (S : Type*) where
  width : ℕ
  cap : ℕ
  permit : (S→Word width) → Prop

def digit {c:ℕ} (f:S→Word c) (s:S) : Base := (f s).val

def sections (A:Order S) (l:Layer S) : Set (S→Base) :=
  {z | ∃f:S→Word l.width, l.permit f ∧ Represents A l.width f ∧ digit f=z}

def joint (A:Order S) (l:Layer S) : Order S :=
  Algebra.adjoin Base (quotients l.cap A ∪ sections A l)

theorem keep_mem (A:Order S) (l:Layer S) : A≤joint A l :=
  fun _ hv=>Algebra.subset_adjoin (Or.inl (scale_mem l.cap hv))

/-- The old gate family supplies the actual finite words with their actual
widths. A created word is widened from its canonical type at that occurrence. -/
inductive Gate (old:Family S) (l:Layer S) : Family S
  | keep {w f} : old w f → Gate old l w f
  | constant (w:ℕ) (z:ℤ) : Gate old l w (fun _=>(z:Word w))
  | add {w f g} : Gate old l w f → Gate old l w g → Gate old l w (fun s=>f s+g s)
  | sub {w f g} : Gate old l w f → Gate old l w g → Gate old l w (fun s=>f s-g s)
  | mul {w f g} : Gate old l w f → Gate old l w g → Gate old l w (fun s=>f s*g s)
  | reciprocal {w f g} : Gate old l w f → (∀s,f s*g s=1) → Gate old l w g
  | project {w v f} (h:v≤w) : Gate old l w f → Gate old l v (fun s=>narrow h (f s))
  | quotient {w b f} (h:b≤l.cap) : old (b+w) f → (∀s,2^b∣(f s).val) →
      Gate old l w (fun s=>publicShift w b (f s))
  | section_ {w f} (h:l.width≤w) : old l.width f → l.permit f →
      Gate old l w (fun s=>((f s).val:Word w))

def Exact (old:Family S) (A:Order S) := ∀ w f,old w f ↔ Represents A w f

theorem sound {old:Family S} {A:Order S} (model:Exact old A) {l:Layer S} {w f}
    (hf:Gate old l w f) : Represents (joint A l) w f := by
  induction hf with
  | keep h =>
    obtain ⟨v,hv,ev⟩ := (model _ _).mp h
    exact ⟨v,keep_mem A l hv,ev⟩
  | constant w z => exact ⟨_,(joint A l).algebraMap_mem (z:Base),fun _=>map_intCast _ _⟩
  | add _ _ ih jh =>
    obtain ⟨v,hv,ev⟩:=ih;obtain ⟨u,hu,eu⟩:=jh
    exact ⟨v+u,(joint A l).add_mem hv hu,fun s=>(map_add _ _ _).trans (congrArg₂ (·+·) (ev s) (eu s))⟩
  | sub _ _ ih jh =>
    obtain ⟨v,hv,ev⟩:=ih;obtain ⟨u,hu,eu⟩:=jh
    exact ⟨v-u,(joint A l).sub_mem hv hu,fun s=>(map_sub _ _ _).trans (congrArg₂ (·-·) (ev s) (eu s))⟩
  | mul _ _ ih jh =>
    obtain ⟨v,hv,ev⟩:=ih;obtain ⟨u,hu,eu⟩:=jh
    exact ⟨v*u,(joint A l).mul_mem hv hu,fun s=>(map_mul _ _ _).trans (congrArg₂ (·*·) (ev s) (eu s))⟩
  | @reciprocal w f g _ legal ih =>
    obtain ⟨v,hv,ev⟩:=ih
    refine ⟨v^(Fintype.card (Word w)ˣ-1),(joint A l).pow_mem hv _,fun s=>?_⟩
    change reduce w (v s ^ _)=_
    rw [map_pow,ev];exact unit_reciprocal_power _ _ (legal s)
  | project h _ ih =>
    obtain ⟨v,hv,ev⟩:=ih
    exact ⟨v,hv,fun s=>(reduce_narrow h (v s)).symm.trans (congrArg (narrow h) (ev s))⟩
  | @quotient w b f cap h legal =>
    obtain ⟨v,hv,ev⟩:=(model _ _).mp h
    have hd (s:S) : (2:Base)^b∣v s := (word_divisible_iff w b _).mp (by rw [ev];exact legal s)
    choose q hq using hd
    have num : scale b q=v := funext fun s=>(hq s).symm
    have mem : scale l.cap q ∈ A := by
      convert scale_mem (l.cap-b) (num ▸ hv : scale b q∈A) using 1
      funext s;simp only [scale,←mul_assoc,←pow_add,Nat.sub_add_cancel cap]
    refine ⟨q,Algebra.subset_adjoin (Or.inl mem),fun s=>?_⟩
    change reduce w (q s)=publicShift w b (f s)
    rw [←ev,hq];exact (scaled_word w b (q s)).2.symm
  | @section_ w f _ h legal =>
    exact ⟨digit f,Algebra.subset_adjoin (Or.inr ⟨f,legal,(model _ _).mp h,rfl⟩),fun s=>map_natCast _ _⟩

end Paper7.CreationOrder
