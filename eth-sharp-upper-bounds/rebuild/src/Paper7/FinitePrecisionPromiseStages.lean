import Paper7.FinitePrecisionPromiseBase
import Mathlib.Algebra.Algebra.Pi

/-! On an actual promise, saturated numerators of one parallel phase
generate a coordinatewise algebra. Exact lifts characterize all
finite-precision gate semantics, with no off-promise legality test. -/

namespace Paper7.PromisePrecision

open FinitePrecision
open TruncatedProbeMenu (Base reduce)

variable {I S : Type*}

def scale (a : ℕ) (v : S→Base) : S→Base := fun s=>(2:Base)^a*v s

def evaluationOrder (raw : I→S→ℤ) : Subalgebra Base (S→Base) :=
  Algebra.adjoin Base (Set.range (fun i s=>(raw i s : Base)))

def quotients (a : ℕ) (A : Subalgebra Base (S→Base)) : Set (S→Base) :=
  {v | scale a v∈A}

def phaseOrder (a : ℕ) (A : Subalgebra Base (S→Base)) : Subalgebra Base (S→Base) :=
  Algebra.adjoin Base (quotients a A)

def scheduleOrder (raw : I→S→ℤ) : List ℕ→Subalgebra Base (S→Base)
  | []=>evaluationOrder raw
  | a::L=>phaseOrder a (scheduleOrder raw L)

theorem scale_mem (a : ℕ) {A : Subalgebra Base (S→Base)} {v : S→Base} (hv:v∈A) : scale a v∈A :=
  A.mul_mem (A.algebraMap_mem ((2:Base)^a)) hv

theorem phase_includes (a : ℕ) (A : Subalgebra Base (S→Base)) : A≤phaseOrder a A :=
  fun _ hv=>Algebra.subset_adjoin (scale_mem a hv)

theorem cap_quotient {A : Subalgebra Base (S→Base)} {a b : ℕ} (hb:b≤a) {v : S→Base}
    (hv:scale b v∈A) : v∈phaseOrder a A := by
  apply Algebra.subset_adjoin
  change scale a v∈A
  convert scale_mem (a-b) hv using 1
  funext s
  simp only [scale,←mul_assoc,←pow_add,Nat.sub_add_cancel hb]

/-- The head of the list is the most recently available quotient phase.
A quotient takes a predecessor from the preceding list. Operations at a
fixed list include every ordinary word operation and may share values. -/
inductive Program (raw : I→S→ℤ) : List ℕ→(w:ℕ)→(S→Word w)→Prop
  | input (w:ℕ) (i:I) : Program raw [] w (fun s=>(raw i s:Word w))
  | constant (L:List ℕ) (w:ℕ) (z:ℤ) : Program raw L w (fun _=>(z:Word w))
  | add {L w f g} : Program raw L w f → Program raw L w g → Program raw L w (fun s=>f s+g s)
  | sub {L w f g} : Program raw L w f → Program raw L w g → Program raw L w (fun s=>f s-g s)
  | mul {L w f g} : Program raw L w f → Program raw L w g → Program raw L w (fun s=>f s*g s)
  | reciprocal {L w f g} : Program raw L w f → (∀ s,f s*g s=1) → Program raw L w g
  | project {L w h f} (hw:h≤w) : Program raw L w f → Program raw L h (fun s=>narrow hw (f s))
  | keep {L w f} (a:ℕ) : Program raw L w f → Program raw (a::L) w f
  | quotient {L w a b f} (hb:b≤a) : Program raw L (b+w) f → (∀s,2^b∣(f s).val) →
      Program raw (a::L) w (fun s=>publicShift w b (f s))

def Represents (A : Subalgebra Base (S→Base)) (w : ℕ) (f : S→Word w) : Prop :=
  ∃v∈A, ∀s, reduce w (v s)=f s

theorem program_sound {raw:I→S→ℤ} {L w f} (hf:Program raw L w f) :
    Represents (scheduleOrder raw L) w f := by
  induction hf with
  | input w i =>
    exact ⟨_,Algebra.subset_adjoin (Set.mem_range_self i),fun s=>map_intCast _ _⟩
  | constant L w z => exact ⟨_,(scheduleOrder raw L).algebraMap_mem (z:Base),fun s=>map_intCast _ _⟩
  | add _ _ hx hy =>
    obtain ⟨x,hx,ex⟩:=hx
    obtain ⟨y,hy,ey⟩:=hy
    exact ⟨_,(scheduleOrder _ _).add_mem hx hy,fun s=>(map_add _ (x s) (y s)).trans (congrArg₂ (·+·) (ex s) (ey s))⟩
  | sub _ _ hx hy =>
    obtain ⟨x,hx,ex⟩:=hx
    obtain ⟨y,hy,ey⟩:=hy
    exact ⟨_,(scheduleOrder _ _).sub_mem hx hy,fun s=>(map_sub _ (x s) (y s)).trans (congrArg₂ (·-·) (ex s) (ey s))⟩
  | mul _ _ hx hy =>
    obtain ⟨x,hx,ex⟩:=hx
    obtain ⟨y,hy,ey⟩:=hy
    exact ⟨_,(scheduleOrder _ _).mul_mem hx hy,fun s=>(map_mul _ (x s) (y s)).trans (congrArg₂ (·*·) (ex s) (ey s))⟩
  | @reciprocal L w f g hf legal ih =>
    obtain ⟨v,hv,ev⟩:=ih
    refine ⟨v^(Fintype.card (Word w)ˣ-1),(scheduleOrder _ _).pow_mem hv _,fun s=>?_⟩
    change reduce w (v s ^ _)=_
    rw [map_pow,ev];exact unit_reciprocal_power _ _ (legal s)
  | project hw _ ih =>
    obtain ⟨v,hv,ev⟩:=ih
    exact ⟨v,hv,fun s=>(reduce_narrow hw (v s)).symm.trans (congrArg (narrow hw) (ev s))⟩
  | keep a _ ih =>
    obtain ⟨v,hv,ev⟩:=ih
    exact ⟨v,phase_includes _ _ hv,ev⟩
  | @quotient L w a b f hb hf legal ih =>
    obtain ⟨v,hv,ev⟩:=ih
    have hd (s:S) : (2:Base)^b∣v s :=
      (word_divisible_iff w b (v s)).mp (by rw [ev];exact legal s)
    choose q hq using hd
    have hs : scale b q=v := funext fun s=>(hq s).symm
    refine ⟨q,cap_quotient hb (hs ▸ hv),fun s=>?_⟩
    change reduce w (q s)=publicShift w b (f s)
    rw [←ev,hq];exact (scaled_word w b (q s)).2.symm

/-- Tables admitting an independently chosen finite word program at every
requested width form an algebra over all odd-localized constants. -/
def realizable (raw:I→S→ℤ) (L:List ℕ) : Subalgebra Base (S→Base) where
  carrier := {v | ∀w,Program raw L w (fun s=>reduce w (v s))}
  algebraMap_mem' := by
    intro r w
    convert Program.constant (raw:=raw) L w ((reduce w r).val:ℤ) using 1
    funext s;simp
  add_mem' := by
    intro x y hx hy w
    simpa only [Pi.add_apply,map_add] using (hx w).add (hy w)
  mul_mem' := by
    intro x y hx hy w
    simpa only [Pi.mul_apply,map_mul] using (hx w).mul (hy w)

theorem order_realizable (raw:I→S→ℤ) (L:List ℕ) : scheduleOrder raw L≤realizable raw L := by
  induction L with
  | nil =>
    apply Algebra.adjoin_le
    rintro v ⟨i,rfl⟩ w
    simpa only [map_intCast] using Program.input (raw:=raw) w i
  | cons a L ih =>
    apply Algebra.adjoin_le
    intro v hv w
    have hp : Program raw L (a+w) (fun s=>reduce (a+w) ((2:Base)^a*v s)) := ih hv (a+w)
    have hlegal (s:S) := (scaled_word w a (v s)).1
    convert Program.quotient (a:=a) (le_refl a) hp hlegal using 1
    funext s;exact (scaled_word w a (v s)).2.symm

/-- Every actual finite word table generated on the supplied promise has,
and every table with such a lift admits, a schedule-conforming program. -/
theorem arbitrary_promise_iff (raw:I→S→ℤ) (L:List ℕ) (w:ℕ) (f:S→Word w) :
    Program raw L w f ↔ Represents (scheduleOrder raw L) w f := by
  constructor
  · exact program_sound
  · rintro ⟨v,hv,ev⟩
    exact funext ev ▸ order_realizable raw L hv w

#print axioms program_sound
#print axioms order_realizable
#print axioms arbitrary_promise_iff

end Paper7.PromisePrecision
