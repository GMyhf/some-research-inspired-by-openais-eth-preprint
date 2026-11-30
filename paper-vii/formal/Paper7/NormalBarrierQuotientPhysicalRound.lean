import Paper7.NativeDfsExternalCycle
import Paper7.NativeDfsFileCallSpace

/-! A sampler may call the same small program repeatedly while streaming its
answers onto a separate tape. One call restores the origin of every work
head, erases the scratch, and leaves the next framed state on the source. -/
namespace Paper7.NormalBarrier.QuotientRecovery.Collection
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
open NativeDfsControl NativeDfsControl.Exchange NativeDfsControl.Exchange.Controller
open CircuitLanguages.Preparation.Scratch CircuitLanguages.Preparation.Scratch.Map
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def startControl (D : Decider) (o : Fin D.k) :=
  Sequential.registers false (pc issue) (fun _ : Fin (FixedOrigin.binary D o).q => false)

theorem call (D : Decider) (o : Fin D.k) (b : Fin (FixedOrigin.binary D o).q → Bool)
    (x y : Bits) (t W : ℕ)
    (returns : FileCall.Returns D o (Fields.word (true::x)) (Fields.word (true::y)) t W) :
    let A := Sequential.leftState b (stage D.k issue (source true x) [])
    ∃ u ≤ fee x y t, ∃ c,
      run (table D o) A u = Sequential.leftState c (stage D.k done_ (source true y) []) ∧
      (table D o).table[code (read (run (table D o) A u))] = none ∧ Contained (table D o) A u (room x y W) := by
  let P := wiring D o
  let L := host D.k
  let R := FixedOrigin.binary D o
  let A := stage D.k issue (source true x) []
  let cool := stage D.k stamp (source true x) (source true y)
  obtain ⟨v,cost,halt,home,tapes,_,used⟩ := FixedOrigin.ordinary D o (true::x) (true::y) t W
    ⟨returns.1,returns.2.1,returns.2.2.1⟩ returns.2.2.2
  let S := run R.machine (R.initial (Fields.word (source true x))) v
  have fixed_ : Subroutine.enter P A = R.initial (Fields.word (source true x)) := transferred D o _
  have return_ : Subroutine.leave P A.register S = cool := backed D o _ _ A.register S home tapes
  let H := 16*((true::x).length+(true::y).length+W+1)
  obtain ⟨u,hu,within,returned⟩ := Subroutine.bounded P L R.machine b A v H
    (placed_stop D.k false _ []) rfl (by rw [fixed_]; exact halt) (by rw [fixed_]; exact used)
  rw [fixed_,show Subroutine.leave P A.register (run R.machine _ v)=cool from return_] at returned
  let l := sweepTime (source true x) (source true y)+2
  obtain ⟨u',hu',next,arrive⟩ := travel D o S.register stamp (source true x) (source true y)
    (source true y) true l (all_moved _ true y)
  have full := Subroutine.joined_space (table D o) _ _ u u' H l returned within next
  have same : l = sweepTime (source false x) (source false y)+2 := by
    unfold l sweepTime width
    simp only [source_length]
  have end_ := (Sequential.run_add (table D o) _ u u').trans
    ((congrArg (fun a => run (table D o) a u') returned).trans arrive)
  refine ⟨u+u',?_,S.register,end_,?_,?_⟩
  · change u+u' ≤ 28*((false::x).length+(true::y).length+t+1)+2+sweepTime _ _+2
    simp only [List.length_cons] at cost ⊢
    omega
  · rw [end_]
    apply Subroutine.caller_stopped
    · exact placed_stop D.k true _ []
    · rfl
  · change Contained _ _ _ (max H (sweepTime _ _+2))
    rw [←same]
    exact full

end Paper7.NormalBarrier.QuotientRecovery.Collection

#print axioms Paper7.NormalBarrier.QuotientRecovery.Collection.call
