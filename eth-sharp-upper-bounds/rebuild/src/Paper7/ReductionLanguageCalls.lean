import Paper7.ReductionPolynomialSize

/-! Language consequences of actual call/resume traces on a fixed
ordinary machine. A supplied solver contract must hold between the
real caller configurations, including all data transport. -/
namespace Paper7.ReductionLanguages
open WordSimulation.MultiTape ReductionCalls Filter Asymptotics
variable {Q A : Type}

structure CallSimulation (D : Decider) (L : Language) (answer : Q→A) (price : Q→ℕ) where
  plan : Input→Plan (Config D.q D.k 2) Q A Bool
  initial : ∀x,start (plan x)=D.initial x
  implementation : ∀x,Implemented (fun s t=>step D.machine s=t) answer price (plan x)
  terminal : ∀x,D.stopped (finish answer (plan x))
  readout : ∀x,(finish answer (plan x)).register D.accept=result answer (plan x)
  correct : ∀x,result answer (plan x)=true↔L x

namespace CallSimulation
variable {D : Decider} {L : Language} {answer : Q→A} {price : Q→ℕ}
variable (P : CallSimulation D L answer price)

def cost (x : Input) := localWork answer (P.plan x)+((queries answer (P.plan x)).map price).sum

theorem decides (T : ℕ→ℕ) (bound : ∀x,P.cost x≤T x.1) : DecidesWithin D L T := by
  intro x
  obtain ⟨t,run,small⟩:=machine_sequence D.machine answer price (P.plan x) (P.implementation x)
  rw [P.initial] at run
  refine ⟨t,small.trans (bound x),?_,?_⟩
  · rw [run];exact P.terminal x
  · rw [run,P.readout];exact P.correct x

theorem worst (R q B : ℕ→ℕ)
    (localBound : ∀x,localWork answer (P.plan x)≤R x.1)
    (count : ∀x,(queries answer (P.plan x)).length≤q x.1)
    (call : ∀x,∀z∈queries answer (P.plan x),price z≤B x.1) :
    DecidesWithin D L (fun N=>R N+q N*B N) := by
  apply P.decides
  intro x
  exact Nat.add_le_add (localBound x) ((bounded_sum _ _ (B x.1) (call x)).trans
    (Nat.mul_le_mul_right (B x.1) (count x)))

theorem weak (R q B : ℕ→ℕ)
    (localBound : ∀x,localWork answer (P.plan x)≤R x.1)
    (count : ∀x,(queries answer (P.plan x)).length≤q x.1)
    (call : ∀x,∀z∈queries answer (P.plan x),price z≤B x.1)
    (rsmall : SmallLog R) (qsmall : SmallLog q) (bsmall : SmallLog B) : Weak L := by
  refine ⟨D,fun N=>R N+q N*B N,P.worst R q B localBound count call,?_⟩
  exact (smallLog_iff_subexponential _).mp (sum_calls_small rsmall qsmall bsmall)

end CallSimulation

theorem small_nonnegative_part {f g : ℕ→ℝ}
    (small : g =o[atTop] (fun N=>(N:ℝ)))
    (positive : ∀ᶠN in atTop,0≤f N)
    (bound : ∀ᶠN in atTop,f N≤g N) : f =o[atTop] (fun N=>(N:ℝ)) := by
  apply IsBigO.trans_isLittleO (g:=g) ?_ small
  apply IsBigO.of_bound 1
  filter_upwards [positive,bound] with N pos le
  simp only [Real.norm_eq_abs,abs_of_nonneg pos,abs_of_nonneg (pos.trans le),one_mul]
  exact le

theorem compiler_budget {K : ℕ→ℕ} {rate : ℕ→ℝ}
    (positive : ∀ᶠN in atTop,0≤rate N)
    (small : (fun N=>Real.log ((K N:ℝ)+1)+rate N) =o[atTop] (fun N=>(N:ℝ))) :
    SmallLog K ∧ rate =o[atTop] (fun N=>(N:ℝ)) := by
  have nonneg (N : ℕ) : 0≤Real.log ((K N:ℝ)+1) := Real.log_nonneg (by
    have h:0≤(K N:ℝ):=Nat.cast_nonneg _;linarith)
  constructor
  · exact small_nonnegative_part small (Eventually.of_forall nonneg)
      (positive.mono (fun N h=>by linarith))
  · exact small_nonnegative_part small positive
      (Eventually.of_forall (fun N=>by have h:=nonneg N;linarith))

theorem compiled_native_weak {D : Decider} {L : Language} {answer : Q→A} {price : Q→ℕ}
    (P : CallSimulation D L answer price) (K B : ℕ→ℕ) (rate : ℕ→ℝ)
    (localBound : ∀x,localWork answer (P.plan x)≤K x.1)
    (one : ∀x,(queries answer (P.plan x)).length≤1)
    (call : ∀x,∀z∈queries answer (P.plan x),price z≤B x.1)
    (C : ℝ) (a : ℕ) (Cpos : 1≤C)
    (positive : ∀ᶠN in atTop,0≤rate N)
    (solver : ∀ᶠN in atTop,(B N:ℝ)≤C*((N:ℝ)+1)^a*(2:ℝ)^(rate N))
    (budget : (fun N=>Real.log ((K N:ℝ)+1)+rate N) =o[atTop] (fun N=>(N:ℝ))) : Weak L := by
  obtain ⟨ksmall,rsmall⟩:=compiler_budget positive budget
  have bsmall := (smallLog_iff_subexponential B).mpr
    (polynomial_exponential rsmall C a Cpos positive solver)
  apply P.weak K (fun _=>1) B localBound one call ksmall ?_ bsmall
  simpa only [SmallLog,Nat.cast_one] using constant_small (Real.log ((1:ℝ)+1))

def Verifier.language (V : Verifier) (c d : ℕ) : Language :=
  fun x=>∃y : Fin (c*(x.1+1)^d)→Bool,Accepts V.decider (pair x y)

theorem weak_congr {L K : Language} (eq : ∀x,L x↔K x) (h : Weak L) : Weak K := by
  obtain ⟨D,T,correct,small⟩:=h
  refine ⟨D,T,?_,small⟩
  intro x
  obtain ⟨t,bound,stop,yes⟩:=correct x
  exact ⟨t,bound,stop,yes.trans (eq x)⟩

theorem strong_congr {L K : Language} (eq : ∀x,L x↔K x) (h : Strong L) : Strong K := by
  intro ε pos
  obtain ⟨D,T,C,correct,Cpos,bound⟩:=h ε pos
  refine ⟨D,T,C,?_,Cpos,bound⟩
  intro x
  obtain ⟨t,small,stop,yes⟩:=correct x
  exact ⟨t,small,stop,yes.trans (eq x)⟩

theorem verifier_weak_criterion (h : ∀V : Verifier,∀c d,Weak (V.language c d)) : WeakNP := by
  intro L np
  obtain ⟨V,c,d,rep⟩:=np
  exact weak_congr (fun x=>(rep x).symm) (h V c d)

theorem verifier_strong_criterion (h : ∀V : Verifier,∀c d,Strong (V.language c d)) : StrongNP := by
  intro L np
  obtain ⟨V,c,d,rep⟩:=np
  exact strong_congr (fun x=>(rep x).symm) (h V c d)

#print axioms CallSimulation.decides
#print axioms compiled_native_weak
#print axioms verifier_weak_criterion
#print axioms verifier_strong_criterion
end Paper7.ReductionLanguages
