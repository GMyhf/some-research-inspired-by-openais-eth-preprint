import Paper7.GlobalParityModulusMenu

/-! GB6 on the original ordinary SAT verifier, its public input, and one
flat fair tape of the measured length. The complete physically emitted
request list is empty on failed field construction; otherwise its four
original lowest-bit requests all use the first selected degree n+1
quotient. Probabilities count the fair tapes of this same machine. -/
namespace Paper7.GlobalParityExactRandomReduction
open GlobalParityBareModulusData GlobalParityBareModulusRequests GlobalParityModulusMenu GlobalParityModulusCoins
open GlobalParitySelectedFour GlobalParityModulusSamples
open NativeDfsControl.Files NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionFixedPhysicalMap
open scoped Classical

def totalCoins (c e:ℕ) (x:Input) := coins (amount c e x)

theorem coin_file (c e:ℕ) : Computed (fun x:Input=>x) (fun x=>Fields.word (tally (totalCoins c e x))) := by
  let src:=fun x:Input=>Fields.bits x
  let input:=fun x:Input=>fun _:Fin 1=>x.1
  have sizes (j:Fin 1) : Prints src (fun x=>tally (input x j)) :=
    (copy src).length_.congr (fun _=>congrArg tally List.length_ofFn)
  have nn : Prints src (fun x=>tally (amount c e x)) :=
    (NativeDfsControl.Files.term src (by decide:1≤252) input sizes (GlobalParityTrialHeader.budget c e (.var 0))).congr
      (fun x=>congrArg tally (GlobalParityTrialHeader.budget_ c e (.var 0) (input x)))
  have r : Prints src (fun x=>tally (trials (amount c e x))) := by
    by_cases h:c=0
    · subst c;exact (constant src []).congr (fun x=>by simp [amount,trials,tally])
    · exact (nn.successor.tallyTimes 8).congr (fun x=>by have nz:amount c e x≠0:=Nat.mul_ne_zero h (pow_ne_zero _ (Nat.succ_ne_zero _));rw [trials,if_neg nz])
  let p:=fun x=>GlobalParityPhysicalModulusFile.dims (amount c e x+1) (trials (amount c e x))
  have fs (j:Fin 2) : Prints src (fun x=>tally (p x j)) := by fin_cases j <;>first | exact nn.successor | exact r
  let W:Term 2:=.var 0;let R:Term 2:=.var 1
  let len:= (R.times W).plus ((Term.constant 4).times (W.plus W))
  have result : Prints src (fun x=>tally (totalCoins c e x)) :=
    (NativeDfsControl.Files.term src (by decide:2≤252) p fs len).congr
      (fun x=>by apply congrArg tally;simp only [len,Term.plus,Term.eval,Bin.eval,Term.times_value];rfl)
  have phys:=GlobalParityModulusMenu.printed result
  simpa only [Exec,src,Fields.word_bits] using phys

noncomputable def answer (V:Verifier) (t:Tape c e) (i:Fin 4) :=
  parity (field t) (GlobalParityOrdinary.S V t.x (n t)) (samples t i)

def positive (V:Verifier) (t:Tape c e) : Prop :=
  gate t=true ∧ ¬∀i,answer V t i=0

theorem exact_event (V:Verifier) (t:Tape c e) : positive V t ↔
    GlobalParitySelectedFour.accepts (GlobalParityOrdinary.S V t.x (n t)) (words t) (samples t) := by
  unfold positive GlobalParityBareModulusData.gate answer GlobalParityBareModulusRequests.field GlobalParitySelectedFour.accepts
  cases GlobalParitySelectedFour.pick (words t) <;>simp

theorem one_sided (V:Verifier) (x:Input) (absent:¬∃u:Fin (amount c e x)→Bool,Accepts V.decider (ReductionLanguages.pair x u))
    (raw:Fin (totalCoins c e x)→Bool) : ¬positive V (⟨x,raw⟩:Tape c e) := by
  let t:Tape c e:=⟨x,raw⟩
  have eq:=Finset.not_nonempty_iff_eq_empty.mp (mt (GlobalParityOrdinary.support_present V x (n t)).mp absent)
  apply mt (exact_event V t).mp
  change ¬GlobalParitySelectedFour.accepts (GlobalParityOrdinary.S V x (n t)) (words t) (samples t);rw [eq]
  exact no_false_positive (words t) (samples t) 

theorem probability (V:Verifier) (x:Input) (sat:∃u:Fin (amount c e x)→Bool,Accepts V.decider (ReductionLanguages.pair x u)) :
    (1-Real.exp (-4))*(1-(3/4:ℝ)^4) ≤
    (Fintype.card {raw:Fin (totalCoins c e x)→Bool//positive V (⟨x,raw⟩:Tape c e)}:ℝ)/2^(totalCoins c e x) := by
  let E:=Equiv.subtypeEquivRight (fun raw:Fin (totalCoins c e x)→Bool=>exact_event V (⟨x,raw⟩:Tape c e))
  rw [Fintype.card_congr E];exact fair_acceptance V x (amount c e x) sat

theorem original (V:Verifier) (c e:ℕ) :
    Computed (fun x:Input=>x) (fun x=>Fields.word (tally (totalCoins c e x))) ∧
    (∀x:Input,totalCoins c e x≤8*(amount c e x+1)*(amount c e x+1)+8*(amount c e x+1)) ∧
    Exec (@bare c e) (fun t=>[gate t]) ∧
    ∃q:Fin 4→Tape c e→Input,
      (∀i,Computed (fun t=>Fields.word (bare t)) (q i)) ∧
      Exec bare (fun t=>Scratch.Map.records ((calls q t).map Fields.bits)) ∧
      (∀t,(calls q t).length=if gate t then 4 else 0) ∧
      (∀i t,GlobalParityWholeRequest.Answers (q i t) (answer V t i).val) ∧
      (∀x:Input,(¬∃u:Fin (amount c e x)→Bool,Accepts V.decider (ReductionLanguages.pair x u))→
        ∀raw:Fin (totalCoins c e x)→Bool,¬positive V (⟨x,raw⟩:Tape c e)) ∧
      ((1/2:ℝ)<(1-Real.exp (-4))*(1-(3/4:ℝ)^4)) ∧
      ∀x:Input,(∃u:Fin (amount c e x)→Bool,Accepts V.decider (ReductionLanguages.pair x u))→
        (1-Real.exp (-4))*(1-(3/4:ℝ)^4)≤(Fintype.card
          {raw:Fin (totalCoins c e x)→Bool//positive V (⟨x,raw⟩:Tape c e)}:ℝ)/2^(totalCoins c e x) := by
  obtain ⟨q,run_,answers⟩:=GlobalParityBareModulusRequests.requested V c e
  exact ⟨coin_file c e,fun x=>bound (amount c e x),GlobalParityModulusMenu.printed (gate_file c e),
    q,run_,schedule q run_,call_count q,answers,fun x=>one_sided V x,greater_half,fun x=>probability V x⟩

#print axioms original
end Paper7.GlobalParityExactRandomReduction
