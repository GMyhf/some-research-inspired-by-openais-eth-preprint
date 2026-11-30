import Paper7.FinitePrecisionCorrelatedSchedule
import Paper7.FinitePrecisionActiveWidths

/-! Typed bounded observations and creation-time sections freeze on the
residue classes of the common input coordinates. Their number is unrestricted. -/

namespace Paper7.CorrelatedDegree

open MvPolynomial TruncatedProbeMenu PromisePrecision FinitePrecision

variable {I S : Type} {raw : I→S→Base} {c : ℕ}

def Cellwise (raw : I→S→Base) (c w : ℕ) (f : S→Word w) : Prop :=
  ∀t : I→Word c,∃P : MvPolynomial I Base,
    ∀s,(∀i,reduce c (raw i s)=t i) → reduce w (eval (fun i=>raw i s) P)=f s

theorem Cellwise.polynomial {w : ℕ} {f : S→Word w} (P : MvPolynomial I Base)
    (hP : ∀s,reduce w (eval (fun i=>raw i s) P)=f s) : Cellwise raw c w f :=
  fun _=>⟨P,fun s _=>hP s⟩

theorem Cellwise.input (w : ℕ) (i : I) : Cellwise raw c w (fun s=>reduce w (raw i s)) :=
  .polynomial (X i) (fun _=>by rw [eval_X])

theorem Cellwise.constant (w : ℕ) (z : Base) : Cellwise raw c w (fun _=>reduce w z) :=
  .polynomial (C z) (fun _=>by rw [eval_C])

theorem Cellwise.add {w : ℕ} {f g : S→Word w} (hf : Cellwise raw c w f) (hg : Cellwise raw c w g) :
    Cellwise raw c w (fun s=>f s+g s) := by
  intro t
  obtain ⟨P,hP⟩ := hf t
  obtain ⟨Q,hQ⟩ := hg t
  exact ⟨P+Q,fun s hs=>by rw [map_add,map_add,hP s hs,hQ s hs]⟩

theorem Cellwise.sub {w : ℕ} {f g : S→Word w} (hf : Cellwise raw c w f) (hg : Cellwise raw c w g) :
    Cellwise raw c w (fun s=>f s-g s) := by
  intro t
  obtain ⟨P,hP⟩ := hf t
  obtain ⟨Q,hQ⟩ := hg t
  exact ⟨P-Q,fun s hs=>by rw [map_sub,map_sub,hP s hs,hQ s hs]⟩

theorem Cellwise.mul {w : ℕ} {f g : S→Word w} (hf : Cellwise raw c w f) (hg : Cellwise raw c w g) :
    Cellwise raw c w (fun s=>f s*g s) := by
  intro t
  obtain ⟨P,hP⟩ := hf t
  obtain ⟨Q,hQ⟩ := hg t
  exact ⟨P*Q,fun s hs=>by rw [map_mul,map_mul,hP s hs,hQ s hs]⟩

theorem Cellwise.reciprocal {w : ℕ} {f g : S→Word w} (hf : Cellwise raw c w f)
    (legal : ∀s,f s*g s=1) : Cellwise raw c w g := by
  intro t
  obtain ⟨P,hP⟩ := hf t
  refine ⟨P^(Fintype.card (Word w)ˣ-1),fun s hs=>?_⟩
  rw [map_pow,map_pow,hP s hs]
  exact unit_reciprocal_power _ _ (legal s)

theorem Cellwise.project {w h : ℕ} {f : S→Word w} (hh : h≤w) (hf : Cellwise raw c w f) :
    Cellwise raw c h (fun s=>narrow hh (f s)) := by
  intro t
  obtain ⟨P,hP⟩ := hf t
  exact ⟨P,fun s hs=>(reduce_narrow hh _).symm.trans (congrArg (narrow hh) (hP s hs))⟩

theorem eval_congruent {q : ℕ} (P : MvPolynomial I Base) (x y : I→Base)
    (e : ∀i,reduce q (x i)=reduce q (y i)) :
    reduce q (eval x P)=reduce q (eval y P) := by
  rw [mapped_eval,mapped_eval]
  exact congrArg (fun z : I→Word q=>eval z (P.map (reduce q))) (funext e)

theorem Cellwise.fixed {w : ℕ} {f : S→Word w} (hw : w≤c) (hf : Cellwise raw c w f)
    (t : I→Word c) : ∃b : Word w,∀s,(∀i,reduce c (raw i s)=t i) → f s=b := by
  obtain ⟨P,hP⟩ := hf t
  refine ⟨reduce w (eval (fun i=>((t i).val : Base)) P),fun s hs=>?_⟩
  rw [←hP s hs]
  apply eval_congruent
  intro i
  rw [←reduce_narrow hw,←reduce_narrow hw]
  congr 1
  rw [hs,map_natCast]
  exact (ZMod.natCast_zmod_val _).symm

theorem Cellwise.section {w h : ℕ} {f : S→Word h} (hh : h≤c) (hf : Cellwise raw c h f) :
    Cellwise raw c w (fun s=>((f s).val : Word w)) := by
  intro t
  obtain ⟨b,hb⟩ := hf.fixed hh t
  refine ⟨C (b.val : Base),fun s hs=>?_⟩
  simp only [map_natCast,hb s hs]

theorem Cellwise.select {w h : ℕ} {f : S→Word h} (hh : h≤c) (hf : Cellwise raw c h f)
    (g : Word h→S→Word w) (hg : ∀b,Cellwise raw c w (g b)) :
    Cellwise raw c w (fun s=>g (f s) s) := by
  intro t
  obtain ⟨b,hb⟩ := hf.fixed hh t
  obtain ⟨P,hP⟩ := hg b t
  exact ⟨P,fun s hs=>by simpa only [hb s hs] using hP s hs⟩

inductive Controlled (raw : I→S→ℤ) (c : ℕ) : List ℕ→(w:ℕ)→(S→Word w)→Prop
  | input (w : ℕ) (i : I) : Controlled raw c [] w (fun s=>(raw i s : Word w))
  | constant (L : List ℕ) (w : ℕ) (z : ℤ) : Controlled raw c L w (fun _=>(z : Word w))
  | add {L w f g} : Controlled raw c L w f → Controlled raw c L w g → Controlled raw c L w (fun s=>f s+g s)
  | sub {L w f g} : Controlled raw c L w f → Controlled raw c L w g → Controlled raw c L w (fun s=>f s-g s)
  | mul {L w f g} : Controlled raw c L w f → Controlled raw c L w g → Controlled raw c L w (fun s=>f s*g s)
  | reciprocal {L w f g} : Controlled raw c L w f → (∀s,f s*g s=1) → Controlled raw c L w g
  | project {L w h f} (hw : h≤w) : Controlled raw c L w f → Controlled raw c L h (fun s=>narrow hw (f s))
  | section {L w h f} (hw : h≤w) (hc : h≤c) : Controlled raw c L h f →
      Controlled raw c L w (fun s=>((f s).val : Word w))
  | select {L w h f} (hc : h≤c) : Controlled raw c L h f →
      (g : Word h→S→Word w) → (∀b,Controlled raw c L w (g b)) → Controlled raw c L w (fun s=>g (f s) s)
  | keep {L w f} (a : ℕ) : Controlled raw c L w f → Controlled raw c (a::L) w f
  | quotient {L w a b f} (hb : b≤a) : Controlled raw c L (b+w) f → (∀s,2^b∣(f s).val) →
      Controlled raw c (a::L) w (fun s=>publicShift w b (f s))

#print axioms Cellwise.fixed
#print axioms Cellwise.section
#print axioms Cellwise.select

end Paper7.CorrelatedDegree
