import Paper7.CircuitOracleStageWords
import Paper7.CircuitOracleMachine

/-! Resolve every fixed raw position, malformed address and short
derived payload before issuing the stage's target-row probes. Advice
may be instantiated from the genuinely completed oracle afterwards. -/

namespace Paper7.CircuitLanguages.Relativized.Stage
open Hidden ReductionCalls

def answerWith (select : A→Bool⊕C) (table : C→Bool) (q : A) : Bool :=
  (select q).elim id table

def project (select : A→Bool⊕C) : Plan S A Bool O→Plan S C Bool O
  | .done s v => .done s v
  | .localStep s p => .localStep s (project select p)
  | .call s a k => match select a with
    | .inl b => .localStep s (project select (k b))
    | .inr c => .call s c (fun b => project select (k b))

theorem projected (select : A→Bool⊕C) (table : C→Bool) (p : Plan S A Bool O) :
    result table (project select p)=result (answerWith select table) p ∧
    (queries table (project select p)).length≤(queries (answerWith select table) p).length := by
  induction p with
  | done => exact ⟨rfl,le_rfl⟩
  | localStep _ _ ih => exact ih
  | call s a k ih =>
    cases h : select a with
    | inl b =>
      have ⟨out,len⟩ := ih b
      have e : answerWith select table a=b := by simp [answerWith,h]
      simp only [project,h,result,queries,List.length_cons,e]
      exact ⟨out,len.trans (Nat.le_succ _)⟩
    | inr c =>
      have ⟨out,len⟩ := ih (table c)
      have e : answerWith select table a=table c := by simp [answerWith,h]
      simp only [project,h,result,queries,List.length_cons,e]
      exact ⟨out,Nat.succ_le_succ len⟩

def source (P : Scheme) (base : Raw→Bool) (n w D : ℕ) (b : Flags (Coding.count D))
    (q : Word) : Bool⊕Cell (2^n) (2^w) :=
  match decode P.pad q with
  | .invalid => .inl false
  | .raw x y => match cell n w (x,y) with
    | some a => .inr a
    | none => .inl (base (x,y))
  | .derived z => .inl (if h : z.length≤D then b (Coding.address D z h) else false)

noncomputable def realAdvice (P : Scheme) (base : Raw→Bool) (n w D : ℕ)
    (u : World (2^n) (2^w)) :=
  Coding.advice D (fun z => P.oracle (install base n w u) (derived P.pad z))

theorem source_exact (P : Scheme) (base : Raw→Bool) (n w D T : ℕ) (u : World (2^n) (2^w))
    (short : ∀z,P.pad z≤T → z.length≤D) (q : Word) (small : q.length≤T) :
    answerWith (source P base n w D (realAdvice P base n w D u)) (mark u) q=
      P.oracle (install base n w u) q := by
  rw [P.equation (install base n w u) q]
  unfold answerWith source
  cases h : decode P.pad q with
  | invalid => rfl
  | raw x y =>
    simp only [install]
    cases a : cell n w (x,y) <;> rfl
  | derived z =>
    have size : P.pad z=q.length := by rw [decoded_derived _ _ _ h,derived_size _ _ (P.enough z)]
    have ok := short z (size ▸ small)
    simp only [dif_pos ok,Sum.elim_inl,id_eq,realAdvice,Coding.advice_read]
    exact P.derived_bit _ z

theorem clock_plan (P : Scheme) (M : Machine q k) (base : Raw→Bool) (n w D T : ℕ)
    (u : World (2^n) (2^w)) (short : ∀z,P.pad z≤T → z.length≤D)
    (i : Fin (2^n)) :
    let x : ReductionLanguages.Input := ⟨n,(ExposedDigit.bitWord n).symm i⟩
    let p := M.plan 0 (M.initial x) T
    let actual := P.oracle (install base n w u)
    result (mark u) (project (source P base n w D (realAdvice P base n w D u)) p)=
      M.readout (M.execute actual 0 (M.initial x) T) := by
  dsimp only
  let C := M.initial ⟨n,(ExposedDigit.bitWord n).symm i⟩
  let p := M.plan 0 C T
  let actual := P.oracle (install base n w u)
  have exec := M.plan_exact actual 0 T C
  have path := answers_preserve p actual (answerWith (source P base n w D (realAdvice P base n w D u)) (mark u))
    (fun a mem => source_exact P base n w D T u short a (by simpa using exec.2.2 a mem))
  exact (projected _ _ p).1.trans (path.1.trans exec.1)

end Paper7.CircuitLanguages.Relativized.Stage
#print axioms Paper7.CircuitLanguages.Relativized.Stage.clock_plan
