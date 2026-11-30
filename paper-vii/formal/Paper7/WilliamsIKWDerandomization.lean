import Paper7.WilliamsIKWSimulator
import Paper7.WilliamsIKWObstructionCost

/-! One linear-advice nondeterministic simulation agrees with the target
at every yes/no word of each sufficiently hard source length. The full
clock is established by the universal tape stream, while the obstruction
argument forces soundness of every possible guess at those lengths. -/
noncomputable section
namespace Paper7.WilliamsIKW
open Generator ReductionLanguages CircuitLanguages CircuitEncoding WilliamsHierarchy WilliamsCertificate
theorem correctness (collapse:smallCircuits) (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A)
    (V:ReductionLanguages.Verifier) {L:Language} (R:Protocol L):
    ∃K d:ℕ,∀u:Word,
      (∃t,Accepts V.decider (Fields.word (sample p A pos u t).file))→
      (∀t,Accepts V.decider (Fields.word (sample p A pos u t).file)→
        ∀C:Circuit (Fin (witnessWidth p A u.length)),C.eval=(sample p A pos u t).wire→K*(u.length+1)^d<C.gates)→
      ∀b:Budget p A (Rates.k R.shape) R.shape (Rates.setup p A R.shape u),∀x:Fin u.length→Bool,
      let req:Question p A (Rates.k R.shape) R.shape:=⟨Rates.setup p A R.shape u,b,x⟩
      Generator.decision pos V R.verifier req↔L ⟨u.length,x⟩:=by
  obtain ⟨K,d,low⟩:=Rates.fees collapse p A R.shape
  refine ⟨K,d,?_⟩;intro u available hard b x
  let h:=Rates.setup p A R.shape u;let req:Question p A (Rates.k R.shape) R.shape:=⟨h,b,x⟩
  constructor
  · rintro ⟨w,ok⟩;by_contra no
    let g:Guess p A (Rates.k R.shape) R.shape:=⟨req,w⟩
    have valid:Accepts V.decider (Fields.word (sample p A pos u g.table).file):=ok.1
    letI:Fact h.Q.Prime:=⟨h.prime_Q⟩
    let rows:=Setting.row p A (Rates.k R.shape) R.shape h b
    let enum:=Setting.sampleSeed p A h
    have passes (z:Sampling.Seed (Fin g.m) (Fin h.s) (ZMod h.Q)):
        accepted R.shape R.verifier req.target h.Q g.proof_ (NW.responses rows (Extension.value g.function) z):=by
      obtain ⟨i,rfl⟩:=enum.surjective z
      have change_:=Guess.generated (⟨g,i⟩:Guess.Seed)
      exact Eq.mp (congrArg (accepted R.shape R.verifier req.target h.Q g.proof_) change_) (ok.2 i)
    obtain ⟨C,fee,cap,covers⟩:=NW.extracted R req.target no h.Q h.prime_Q.two_le g.proof_ rows
      (Setting.rows_thin p A (Rates.k R.shape) R.shape h b) g.function passes
    have cheap:C.gates≤Rates.gateBill p A R.shape u.length:=fee.trans (Rates.gate_fee p A R.shape u.length)
    obtain ⟨T,small,reads⟩:=low u.length C cheap g.function cap covers
    exact (Nat.not_lt_of_ge small) (hard g.table valid T reads)
  · intro yes_;exact Generator.yes R pos V yes_ available
end Paper7.WilliamsIKW
#print axioms Paper7.WilliamsIKW.correctness
