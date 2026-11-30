import Paper7.NormalBarrierSparseWalshCITapeRadixLoad
import Paper7.NormalBarrierQuotientWalshLoadRun

/-! The one-input ordinary loader transfers its actual tapes to a
four-tape processor. The ticket, both banks and the blank work tape
are the same cells written in the preceding execution. -/
namespace Paper7.NormalBarrier.SparseWalshCI.RadixInput
open WordSimulation.MultiTape QuotientRecovery.WalshTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Loader (Processor tail_ ctrl control frame data placed handoff packet)
def joined (p:Processor):=Sequential.machine machine (placed p) p.entry_
def binary (p:Processor):Decider:=⟨_,_,TrackPairs.machine (b:=2) (joined p),control p,0⟩

set_option maxHeartbeats 1200000 in
theorem execute (p : Processor) (k : ℕ) (xs : List Cell_) (t : ℕ) (dst : Config p.q 4 4)
    (ran : run p.machine (data p (tokens xs) k) t = dst) (stop : Repeat.fetch p.machine dst=none) :
    let x := Fields.word (packet k (packed xs))
    ∃ u ≤ cost k xs.length+1+t, ∃ S : Config p.q 5 4,
      run (binary p).machine ((binary p).initial x) u = TrackPairs.media (b:=2) (Sequential.rightState (ctrl 6) S) ∧
      (binary p).stopped (run (binary p).machine ((binary p).initial x) u) ∧
      Placement.restrict (tail_ 4) (.refl 4) S=dst := by
  let x := packet k (packed xs)
  let C := frame 0 x 0 [] 0 0 0
  let H := frame 6 x x.length (tokens xs) 0 k 0
  obtain ⟨load_,ready⟩ := loaded k xs
  have load : run machine C (cost k xs.length)=H := load_
  let S := run (placed p) (Sequential.transfer p.entry_ H) t
  have result : Placement.restrict (tail_ 4) (.refl 4) S=dst := by
    dsimp only [S,placed];rw [Placement.run_exact,handoff,ran]
  have term : Repeat.fetch (placed p) S=none :=
    (Placement.stopped_exact (tail_ 4) (.refl 4) p.machine S).mpr (result.symm ▸ stop)
  obtain ⟨u,price,done_,path⟩ := Sequential.stopped_composition machine (placed p) p.entry_ p.entry_ C (cost k xs.length) t
    (by rw [load];exact ready) (by rw [load];exact term)
  have physical : run (joined p) (TrackPairs.raw (k:=5) (b:=2) (control p) (Fields.word x)) u = Sequential.rightState (ctrl 6) S := by
    rw [←Loader.raw];rw [load] at path;exact path
  have translated := TrackPairs.run_exact (b:=2) (joined p) (TrackPairs.raw (k:=5) (b:=2) (control p) (Fields.word x)) u
  rw [physical,←TrackPairs.initial (joined p) (control p) (0:Fin (7+p.q+1))] at translated
  change run (binary p).machine ((binary p).initial (Fields.word (packet k (packed xs)))) u = _ at translated
  refine ⟨u,price,S,translated,?_,result⟩
  rw [translated]
  apply (TrackPairs.stopped (b:=2) (joined p) _).mpr
  exact (Sequential.right_stopped ..).mpr term


end Paper7.NormalBarrier.SparseWalshCI.RadixInput
#print axioms Paper7.NormalBarrier.SparseWalshCI.RadixInput.execute

