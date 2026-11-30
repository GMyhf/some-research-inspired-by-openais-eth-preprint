import Paper7.NormalBarrierQuotientWalshLoadFile
import Paper7.CircuitLanguageTrackPairs

/-! The real packet loader and a four-register-bank computation execute
sequentially on shared tapes. The public machine starts from one
ordinary two-track input. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def tail_ (n : ℕ) : Placement.Layout n (n+1) where
  slot := Fin.succ
  lookup := Fin.cases none some
  lookup_slot i := Fin.cases_succ ..
  slot_lookup j i := by
    refine Fin.cases ?_ (fun h => ?_) j
    · intro e; cases e
    · intro eq_; exact congrArg Fin.succ (Option.some.inj (by simpa using eq_)).symm

structure Processor where
  q : ℕ
  machine : Machine q 4 4
  entry_ : Fin q → Bool
def placed (p : Processor) := Placement.machine (tail_ 4) (.refl 4) p.machine
def joined (p : Processor) := Sequential.machine machine (placed p) p.entry_
def control (p : Processor) := Sequential.registers false (ctrl 0) p.entry_
def binary (p : Processor) : Decider := ⟨_,_,TrackPairs.machine (b:=2) (joined p),control p,0⟩
def data (p : Processor) (ds : List Digit) (k : ℕ) : Config p.q 4 4 :=
  ⟨p.entry_,fun _ => 0,Fin.snoc (Files.media (Files.dup ds) (fun _ : Fin 0 => false)).tape (Repeat.tickets k)⟩

theorem handoff (p : Processor) (x : List Bool) (ds : List Digit) (k : ℕ) :
    Placement.restrict (tail_ 4) (.refl 4) (Sequential.transfer p.entry_ (frame 6 x x.length ds 0 k 0)) =
      data p ds k := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;fin_cases i <;>rfl
  · funext i z b;fin_cases i
    · rfl
    · rfl
    · change false=symbol.put (sym none [] z) b
      simp [sym,symbol]
    · rfl

theorem raw (p : Processor) (x : List Bool) :
    Sequential.leftState p.entry_ (frame 0 x 0 [] 0 0 0) = TrackPairs.raw (k:=5) (b:=2) (control p) (Fields.word x) := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;fin_cases i <;> rfl
  · funext i z b
    fin_cases i
    · fin_cases b <;> by_cases neg : z<0 <;> by_cases len : z.toNat<x.length <;>
        simp [frame,sourceGlyph,Relativized.RawWriter.sourceCell,Fields.word,neg,len,
          show (0≤z) ↔ ¬z<0 from not_lt.symm]
    · change symbol.put (sym none [] z) b = _; simp [sym,symbol]
    · change symbol.put (sym none [] z) b = _; simp [sym,symbol]
    · simp [frame]
    · simp [frame,Repeat.tickets]

set_option maxHeartbeats 1200000 in
theorem execute (p : Processor) (k : ℕ) (xs : List Bool) (t : ℕ) (dst : Config p.q 4 4)
    (ran : run p.machine (data p (encoded k xs) k) t = dst) (stop : Repeat.fetch p.machine dst=none) :
    let x := Fields.word (packet k xs)
    ∃ u ≤ cost k xs.length+1+t, ∃ S : Config p.q 5 4,
      run (binary p).machine ((binary p).initial x) u = TrackPairs.media (b:=2) (Sequential.rightState (ctrl 6) S) ∧
      (binary p).stopped (run (binary p).machine ((binary p).initial x) u) ∧
      Placement.restrict (tail_ 4) (.refl 4) S=dst := by
  let x := packet k xs
  let C := frame 0 x 0 [] 0 0 0
  let H := frame 6 x x.length (encoded k xs) 0 k 0
  obtain ⟨load_,ready⟩ := full k xs
  have load : run machine C (cost k xs.length)=H := load_
  let S := run (placed p) (Sequential.transfer p.entry_ H) t
  have result : Placement.restrict (tail_ 4) (.refl 4) S=dst := by
    dsimp only [S,placed];rw [Placement.run_exact,handoff,ran]
  have term : Repeat.fetch (placed p) S=none :=
    (Placement.stopped_exact (tail_ 4) (.refl 4) p.machine S).mpr (result.symm ▸ stop)
  obtain ⟨u,price,done_,path⟩ := Sequential.stopped_composition machine (placed p) p.entry_ p.entry_ C (cost k xs.length) t
    (by rw [load];exact ready) (by rw [load];exact term)
  have physical : run (joined p) (TrackPairs.raw (k:=5) (b:=2) (control p) (Fields.word x)) u = Sequential.rightState (ctrl 6) S := by
    rw [←raw];rw [load] at path;exact path
  have translated := TrackPairs.run_exact (b:=2) (joined p) (TrackPairs.raw (k:=5) (b:=2) (control p) (Fields.word x)) u
  rw [physical,←TrackPairs.initial (joined p) (control p) (0:Fin (7+p.q+1))] at translated
  change run (binary p).machine ((binary p).initial (Fields.word (packet k xs))) u = _ at translated
  refine ⟨u,price,S,translated,?_,result⟩
  rw [translated]
  apply (TrackPairs.stopped (b:=2) (joined p) _).mpr
  exact (Sequential.right_stopped ..).mpr term

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader.execute
