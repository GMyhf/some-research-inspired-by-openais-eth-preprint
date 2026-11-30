import Paper7.CircuitOracleStagePlan
import Paper7.CircuitOracleRows

/-! Diagonalize one genuine clocked ordinary oracle machine. The
selected world defeats its actual same-oracle computation, and every
later modification beyond the frozen query length preserves the error. -/

namespace Paper7.CircuitLanguages.Relativized.Stage
open Hidden ReductionCalls

def input (n : ℕ) (i : Fin (2^n)) : ReductionLanguages.Input := ⟨n,(ExposedDigit.bitWord n).symm i⟩

def rowValue (P : Scheme) (r : Raw→Bool) (n w : ℕ) (i : Fin (2^n)) : Bool :=
  (List.finRange (2^w)).any (fun a => P.oracle r (raw (Coding.bits n i) (Coding.bits w a)))

theorem row_iff (P : Scheme) (r : Raw→Bool) (n w : ℕ) (i : Fin (2^n)) :
    rowValue P r n w i=true ↔ ∃y : Fin w→Bool, P.oracle r (raw (Coding.bits n i) (List.ofFn y))=true := by
  simp only [rowValue,List.any_eq_true,List.mem_finRange,true_and]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨_,h⟩
  · rintro ⟨y,h⟩
    exact ⟨ExposedDigit.bitWord w y,by simpa [Coding.bits] using h⟩

theorem row_status (P : Scheme) (base : Raw→Bool) (u : World (2^n) (2^w)) (i : Fin (2^n)) :
    rowValue P (install base n w u) n w i=u.1 i := by
  simp only [rowValue,P.raw_bit,at_target,mark]
  cases h : u.1 i with
  | false => simp
  | true =>
    simp only [Bool.true_and,List.any_eq_true,List.mem_finRange,true_and,beq_iff_eq]
    exact ⟨u.2 i,rfl⟩

def answerAt (P : Scheme) (M : Machine q k) (r : Raw→Bool) (n T : ℕ) (i : Fin (2^n)) :=
  M.readout (M.execute (P.oracle r) 0 (M.initial (input n i)) T)

theorem stable_answer (P : Scheme) (M : Machine q k) (r s : Raw→Bool) (n T : ℕ)
    (same : ∀u : Raw,(raw u.1 u.2).length≤T → r u=s u) (i : Fin (2^n)) :
    answerAt P M r n T i=answerAt P M s n T i := by
  let p := M.plan 0 (M.initial (input n i)) T
  have first := M.plan_exact (P.oracle r) 0 T (M.initial (input n i))
  have second := M.plan_exact (P.oracle s) 0 T (M.initial (input n i))
  have agree := answers_preserve p (P.oracle r) (P.oracle s) (fun a member =>
    (P.frozen r s T same a (by simpa using first.2.2 a member)).symm)
  exact first.1.symm.trans (agree.1.symm.trans second.1)

theorem stable_row (P : Scheme) (r s : Raw→Bool) (n w T : ℕ) (i : Fin (2^n))
    (fit : 2*n+2+w≤T) (same : ∀u : Raw,(raw u.1 u.2).length≤T → r u=s u) :
    rowValue P r n w i=rowValue P s n w i := by
  simp only [rowValue,P.raw_bit]
  congr 1
  funext a
  apply same
  simpa only [raw_size,Coding.bits_length] using fit

theorem defeat (P : Scheme) (M : Machine q k) (base : Raw→Bool) (n w D T : ℕ)
    (wide : 128≤w) (rows : 16*w≤2^n) (advice : 128*Coding.count D≤2^n)
    (pos : 1≤T) (probes : T≤2^(w/4+1)) (short : ∀z,P.pad z≤T → z.length≤D)
    (fit : 2*n+2+w≤T) :
    ∃u:World (2^n) (2^w),∃i:Fin (2^n),∀later : Raw→Bool,
      (∀v : Raw,(raw v.1 v.2).length≤T → install base n w u v=later v) →
      answerAt P M later n T i≠rowValue P later n w i := by
  let p (b : Flags (Coding.count D)) (i : Fin (2^n)) :=
    project (source P base n w D b) (M.plan 0 (M.initial (input n i)) T)
  have cap (u : World (2^n) (2^w)) (b : Flags (Coding.count D)) (i : Fin (2^n)) :
      (queries (mark u) (p b i)).length≤T := by
    have sim := projected (source P base n w D b) (mark u) (M.plan 0 (M.initial (input n i)) T)
    have bound := (M.plan_exact (answerWith (source P base n w D b) (mark u)) 0 T (M.initial (input n i))).2.1
    exact sim.2.trans (by omega)
  obtain ⟨u,bad⟩ := failing_table (rowExperiment p) wide rows advice pos probes
  let b := realAdvice P base n w D u
  have fail := bad b
  rw [rows_exact p u b T (cap u b)] at fail
  have miss : ∃i,result (mark u) (p b i)≠u.1 i := by
    by_contra! all
    exact fail (funext all)
  obtain ⟨i,hi⟩ := miss
  refine ⟨u,i,fun later same => ?_⟩
  have act := clock_plan P M base n w D T u short i
  change result (mark u) (p b i)=answerAt P M (install base n w u) n T i at act
  rw [←stable_answer P M (install base n w u) later n T same i,←stable_row P (install base n w u) later n w T i fit same,
    row_status,←act]
  exact hi

end Paper7.CircuitLanguages.Relativized.Stage
#print axioms Paper7.CircuitLanguages.Relativized.Stage.defeat
