import Paper7.CircuitLanguagePreparedTape
import Paper7.CircuitLanguageTapeLayout

/-! Sequentially run any original finite-control decider on the actual
prepared tape. The callee receives fresh blank work tapes, all head
positions are checked, and the single finite-control transfer is timed. -/
namespace Paper7.CircuitLanguages.Preparation
open Relativized Counter WordSimulation.MultiTape Placement ReductionLanguages

def call (D : Decider) (out : Fin D.k) (V : Decider) : Decider :=
  pipe (extended D V.k) (Placement.machine (rightLayout out V.k) (Layout.refl 2) V.machine) V.control V.accept

theorem prepared_input (D : Decider) (out : Fin D.k) (V : Decider) (x : Input) (w : Word) (n : ℕ)
    (atStart : (run D.machine (D.initial x) n).head out=0)
    (cells : ∀z b,(run D.machine (D.initial x) n).tape out z b=RawWriter.sourceCell (Fields.word w) z b) :
    let C := run (extended D V.k).machine ((extended D V.k).initial x) n
    restrict (rightLayout out V.k) (Layout.refl 2) (Sequential.transfer V.control C)=V.initial (Fields.word w) := by
  let C := run (extended D V.k).machine ((extended D V.k).initial x) n
  have restricted : restrict (leftLayout D.k V.k) (Layout.refl 2) C=run D.machine (D.initial x) n :=
    (Placement.run_exact _ _ _ _ _).trans (congrArg (fun z => run D.machine z n) (extended_start D V.k x))
  have head : C.head (out.castAdd V.k)=0 :=
    (congrArg (fun s => s.head out) restricted).trans atStart
  have letters (z : ℤ) (b : Fin 2) : C.tape (out.castAdd V.k) z b=RawWriter.sourceCell (Fields.word w) z b :=
    (congrArg (fun s => s.tape out z b) restricted).trans (cells z b)
  apply config_ext
  · rfl
  · funext j
    change C.head (slot out j)=0
    by_cases input : j.val=0
    · simpa [slot,input] using head
    · rw [slot,if_neg input]
      exact (extra_blank D V.k x n j ((Nat.zero_le out.val).trans_lt out.isLt)).1
  · funext j z b
    rw [source_cells]
    change C.tape (slot out j) z b=_
    by_cases input : j.val=0
    · simpa [slot,input] using letters z b
    · rw [slot,if_neg input,if_neg input]
      exact (extra_blank D V.k x n j ((Nat.zero_le out.val).trans_lt out.isLt)).2 z b

theorem called (D : Decider) (out : Fin D.k) (V : Decider) (x : Input) (w : Word) (n u : ℕ)
    (ready : D.stopped (run D.machine (D.initial x) n))
    (head : (run D.machine (D.initial x) n).head out=0)
    (cells : ∀z b,(run D.machine (D.initial x) n).tape out z b=RawWriter.sourceCell (Fields.word w) z b)
    (final : V.stopped (run V.machine (V.initial (Fields.word w)) u)) :
    ∃t≤n+1+u,let Z := run (call D out V).machine ((call D out V).initial x) t
      (call D out V).stopped Z ∧ Z.register (call D out V).accept=
          (run V.machine (V.initial (Fields.word w)) u).register V.accept := by
  let E := extended D V.k
  let T := rightLayout out V.k
  let R := Placement.machine T (Layout.refl 2) V.machine
  let C := run E.machine (E.initial x) n
  let S := Sequential.transfer V.control C
  have left : E.machine.table[code (read C)]=none := by
    apply (stopped_exact (leftLayout D.k V.k) (Layout.refl 2) D.machine C).mpr
    rw [show C=run (Placement.machine (leftLayout D.k V.k) (Layout.refl 2) D.machine) (E.initial x) n from rfl,
      run_exact,extended_start]
    exact ready
  have exactInput : restrict T (Layout.refl 2) S=V.initial (Fields.word w) := prepared_input _ _ _ _ _ _ head cells
  have evaluated : restrict T (Layout.refl 2) (run R S u)=run V.machine (V.initial (Fields.word w)) u :=
    (Placement.run_exact ..).trans (congrArg (fun m => run V.machine m u) exactInput)
  have right : R.table[code (read (run R S u))]=none :=
    (stopped_exact T _ _ _).mpr (by rw [evaluated];exact final)
  obtain ⟨t,le,done,path⟩ := Sequential.stopped_composition E.machine R V.control (fun _ => false)
    (E.initial x) n u left right
  refine ⟨t,le,done,?_⟩
  change (run (Sequential.machine E.machine R V.control) (Sequential.leftState (fun _=>false) (E.initial x)) t).register
      (Sequential.rightRef V.accept)=_
  rw [path]
  exact (Sequential.registers_right ..).trans (congrArg (fun z => z.register V.accept) evaluated)

end Paper7.CircuitLanguages.Preparation
#print axioms Paper7.CircuitLanguages.Preparation.called
