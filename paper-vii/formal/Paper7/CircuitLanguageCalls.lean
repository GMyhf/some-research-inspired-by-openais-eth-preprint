import Paper7.CircuitLanguageBudgets

/-! Substitution of the actual residue word lengths and query counts
into an ordinary fixed machine's checked call/resume trace. -/

namespace Paper7.CircuitLanguages.Cost
open Fields ReductionCalls ReductionLanguages

def budget (A B k n : ℕ) := 2^(A+B*(root k n+1))

theorem sparse_trace {D : Decider} {L : Language} {answer : Input→Bool} {time : ℕ→ℕ}
    (P : CallSimulation D L answer (fun z => time z.1)) (weak : Subexponential time)
    (k K a : ℕ)
    (localSteps : ∀x,localWork answer (P.plan x)≤budget K a k x.1)
    (issued : ∀x,queries answer (P.plan x)=(Sparse.questions x.2 (root k x.1)).map word) :
    ∃T : ℕ→ℕ,∃A B : ℕ,DecidesWithin D L T ∧ ∀n,T n≤budget A B k n := by
  obtain ⟨C,env⟩ := weak_envelope time weak
  let count (n : ℕ) := Sparse.quantity n (root k n)
  let mx (n : ℕ) := 129+19*(k+2)*(root k n)
  let call (n : ℕ) := C*2^(mx n)
  let T (n : ℕ) := budget K a k n+count n*call n
  have ok := P.worst (budget K a k) count call localSteps (fun x => by
    rw [issued,List.length_map,Sparse.question_count]) (fun x z mem => by
      rw [issued] at mem
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
      have sz := Sparse.issued_size (k+1) x.1 (root k x.1) (minima k x.1).1 x.2 s hs
      exact (env s.length).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) sz)))
  refine ⟨T,K+C+132,a+20*(k+2),ok,fun n => ?_⟩
  let d := root k n
  have qc : count n≤2^((k+2)*d+2) := queries_exp (k+1) n d (minima k n).1
  have Cb : C≤2^C := (Nat.lt_two_pow_self (n:=C)).le
  have per : call n≤2^(C+129+19*(k+2)*d) := by
    calc
      _ ≤ 2^C*2^(mx n) := Nat.mul_le_mul_right _ Cb
      _ = _ := by rw [←pow_add]; congr 1; unfold mx d; omega
  have total := Nat.mul_le_mul qc per
  rw [←pow_add] at total
  let E := K+C+131+(a+20*(k+2))*(d+1)
  have bound1 : K+a*(d+1)≤E := by dsimp [E]; nlinarith
  have bound2 : (k+2)*d+2+(C+129+19*(k+2)*d)≤E := by dsimp [E]; nlinarith
  have localMax := Nat.pow_le_pow_right (by decide : 0<2) bound1
  have remote := total.trans (Nat.pow_le_pow_right (by decide : 0<2) bound2)
  change 2^(K+a*(d+1))+count n*call n≤2^(K+C+132+(a+20*(k+2))*(d+1))
  have final : K+C+132+(a+20*(k+2))*(d+1)=E+1 := by dsimp [E]; omega
  rw [final,pow_succ]
  omega

end Paper7.CircuitLanguages.Cost
#print axioms Paper7.CircuitLanguages.Cost.sparse_trace
