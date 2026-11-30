import Paper7.FinitePrecisionPromiseStages

/-! A distinguished final division has saturation as its exact image
before any ordinary suffix. The cap recurrence uses an algebra closure. -/

namespace Paper7.PromisePrecision

open FinitePrecision
open TruncatedProbeMenu (Base reduce)

variable {I S : Type*}

def Terminal (raw:I→S→ℤ) (L:List ℕ) (w a:ℕ) (f:S→Word w) : Prop :=
  ∃g:S→Word (a+w),Program raw L (a+w) g ∧
    ∀s,2^a∣(g s).val ∧ publicShift w a (g s)=f s

theorem promise_terminal_iff (raw:I→S→ℤ) (L:List ℕ) (w a:ℕ) (f:S→Word w) :
    Terminal raw L w a f ↔ ∃v∈quotients a (scheduleOrder raw L),∀s,reduce w (v s)=f s := by
  constructor
  · rintro ⟨g,hg,out⟩
    obtain ⟨v,hv,ev⟩:=program_sound hg
    have hd (s:S) : (2:Base)^a∣v s :=
      (word_divisible_iff w a (v s)).mp (by rw [ev];exact (out s).1)
    choose q hq using hd
    have he : scale a q=v := funext fun s=>(hq s).symm
    have hqmem : scale a q∈scheduleOrder raw L := he ▸ hv
    refine ⟨q,hqmem,fun s=>?_⟩
    calc
      reduce w (q s) = publicShift w a (reduce (a+w) ((2:Base)^a*q s)) := (scaled_word w a _).2.symm
      _ = f s := by rw [←hq,ev];exact (out s).2
  · rintro ⟨v,hv,ev⟩
    refine ⟨fun s=>reduce (a+w) (scale a v s),order_realizable raw L hv (a+w),fun s=>?_⟩
    exact ⟨(scaled_word w a _).1,(scaled_word w a _).2.trans (ev s)⟩

theorem terminal_from_conductor {raw:I→S→ℤ} {L w a} (f:S→Word w)
    (h : ∀v:S→Base, scale a v∈scheduleOrder raw L) : Terminal raw L w a f := by
  apply (promise_terminal_iff _ _ _ _ _).mpr
  refine ⟨fun s=>(f s).val,h _,fun s=>?_⟩
  simp

#print axioms promise_terminal_iff
#print axioms terminal_from_conductor

end Paper7.PromisePrecision
