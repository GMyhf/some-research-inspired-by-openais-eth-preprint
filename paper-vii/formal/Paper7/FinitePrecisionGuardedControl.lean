import Paper7.FinitePrecisionConditionalPadding

/-! The actual ordinary paths of a conditional phase may contain unit
inverses legal only on the selected branch. Guards record reachability;
they are not extra observations or information available to the program. -/

namespace Paper7.CorrelatedDegree

open MvPolynomial TruncatedProbeMenu FinitePrecision PromisePrecision

variable {I S : Type}

inductive Guarded (raw : I→S→Base) (c : ℕ) : (S→Prop)→(w:ℕ)→(S→Word w)→Prop
  | input (G : S→Prop) (w : ℕ) (i : I) : Guarded raw c G w (fun s=>reduce w (raw i s))
  | constant (G : S→Prop) (w : ℕ) (z : Base) : Guarded raw c G w (fun _=>reduce w z)
  | add {G w f g} : Guarded raw c G w f → Guarded raw c G w g → Guarded raw c G w (fun s=>f s+g s)
  | sub {G w f g} : Guarded raw c G w f → Guarded raw c G w g → Guarded raw c G w (fun s=>f s-g s)
  | mul {G w f g} : Guarded raw c G w f → Guarded raw c G w g → Guarded raw c G w (fun s=>f s*g s)
  | reciprocal {G w f g} : Guarded raw c G w f → (∀s,G s → f s*g s=1) → Guarded raw c G w g
  | project {G w h f} (hw : h≤w) : Guarded raw c G w f → Guarded raw c G h (fun s=>narrow hw (f s))
  | section {G w h f} (hw : h≤w) (hc : h≤c) : Guarded raw c G h f → Guarded raw c G w (fun s=>((f s).val : Word w))
  | select {G w h f} (hc : h≤c) : Guarded raw c G h f →
      (g : Word h→S→Word w) → (∀b,Guarded raw c (fun s=>G s ∧ f s=b) w (g b)) →
      Guarded raw c G w (fun s=>g (f s) s)

def GuardedCell (raw : I→S→Base) (c w : ℕ) (G : S→Prop) (f : S→Word w) : Prop :=
  ∀t : I→Word c,∃P : MvPolynomial I Base,
    ∀s,G s → (∀i,reduce c (raw i s)=t i) → reduce w (eval (fun i=>raw i s) P)=f s

theorem fixed_on_guard {raw : I→S→Base} {c w : ℕ} {G : S→Prop} {f : S→Word w}
    (hw : w≤c) (hf : GuardedCell raw c w G f) (t : I→Word c) :
    ∃b : Word w,∀s,G s → (∀i,reduce c (raw i s)=t i) → f s=b := by
  obtain ⟨P,hP⟩ := hf t
  refine ⟨reduce w (eval (fun i=>((t i).val : Base)) P),fun s gs hs=>?_⟩
  rw [←hP s gs hs]
  apply eval_congruent
  intro i
  rw [←reduce_narrow hw,←reduce_narrow hw]
  congr 1
  rw [hs,map_natCast]
  exact (ZMod.natCast_zmod_val _).symm

theorem Guarded.cellwise {raw : I→S→Base} {c G w f} (hf : Guarded raw c G w f) :
    GuardedCell raw c w G f := by
  induction hf with
  | input G w i=>exact fun _=>⟨X i,fun _ _ _=>by rw [eval_X]⟩
  | constant G w z=>exact fun _=>⟨C z,fun _ _ _=>by rw [eval_C]⟩
  | add _ _ ih jh=>
    intro t
    obtain ⟨P,hP⟩:=ih t
    obtain ⟨Q,hQ⟩:=jh t
    exact ⟨P+Q,fun s gs hs=>by rw [map_add,map_add,hP s gs hs,hQ s gs hs]⟩
  | sub _ _ ih jh=>
    intro t
    obtain ⟨P,hP⟩:=ih t
    obtain ⟨Q,hQ⟩:=jh t
    exact ⟨P-Q,fun s gs hs=>by rw [map_sub,map_sub,hP s gs hs,hQ s gs hs]⟩
  | mul _ _ ih jh=>
    intro t
    obtain ⟨P,hP⟩:=ih t
    obtain ⟨Q,hQ⟩:=jh t
    exact ⟨P*Q,fun s gs hs=>by rw [map_mul,map_mul,hP s gs hs,hQ s gs hs]⟩
  | @reciprocal G w f g _ legal ih=>
    intro t
    obtain ⟨P,hP⟩:=ih t
    refine ⟨P^(Fintype.card (Word w)ˣ-1),fun s gs hs=>?_⟩
    rw [map_pow,map_pow,hP s gs hs]
    exact unit_reciprocal_power _ _ (legal s gs)
  | project hw _ ih=>
    intro t
    obtain ⟨P,hP⟩:=ih t
    exact ⟨P,fun s gs hs=>(reduce_narrow hw _).symm.trans (congrArg (narrow hw) (hP s gs hs))⟩
  | «section» _ hc _ ih=>
    intro t
    obtain ⟨b,hb⟩:=fixed_on_guard hc ih t
    exact ⟨C (b.val : Base),fun s gs hs=>by simp only [map_natCast,hb s gs hs]⟩
  | select hc _ g _ ih jh=>
    intro t
    obtain ⟨b,hb⟩:=fixed_on_guard hc ih t
    obtain ⟨P,hP⟩:=jh b t
    exact ⟨P,fun s gs hs=>by
      have e:=hb s gs hs
      simpa only [e] using hP s ⟨gs,e⟩ hs⟩

theorem guarded_conditional [Fintype I] (raw : I→S→Base) (c q a : ℕ)
    (b : (I→Word c)→ℕ) (caps : ∀t,b t≤a)
    (num : ∀t : I→Word c,S→Word (b t+q))
    (programs : ∀t,Guarded raw c (fun s=>∀i,reduce c (raw i s)=t i) (b t+q) (num t))
    (legal : ∀t s,(∀i,reduce c (raw i s)=t i) → 2^(b t)∣(num t s).val)
    (hq : 0<q) :
    ∃v∈integralSpace raw (blockDegree (Fintype.card I) (a+q) c),
      ∀s,reduce q (v s)=publicShift q (b (selectedClass raw c s)) (num (selectedClass raw c s) s) := by
  apply conditional_degree raw c q a b caps num _ legal hq
  intro t
  obtain ⟨P,hP⟩:=(programs t).cellwise t
  exact ⟨P,fun s hs=>hP s hs hs⟩

#print axioms Guarded.cellwise
#print axioms guarded_conditional

end Paper7.CorrelatedDegree
