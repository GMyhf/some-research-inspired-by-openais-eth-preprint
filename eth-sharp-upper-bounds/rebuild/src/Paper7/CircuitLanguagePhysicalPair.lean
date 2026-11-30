import Paper7.CircuitLanguagePhysicalPairLayout

/-! Any ordinary transducer can return its computed value paired with
the entire original binary word. The fixed composite prepares a saved
copy, runs the original transducer and writes the self-delimiting pair
from two real independently positioned source tapes. -/
namespace Paper7.CircuitLanguages.Preparation.PairMedia
open Relativized Counter WordSimulation.MultiTape Placement Sequential ReductionLanguages

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem collected (D : Decider) (a b : Fin D.k) (diff : a≠b) (x q y : Input) (n : ℕ)
    (done : D.stopped (run D.machine (D.initial x) n))
    (ha : (run D.machine (D.initial x) n).head a=0) (ta : (run D.machine (D.initial x) n).tape a=RawWriter.sourceCell q)
    (hb : (run D.machine (D.initial x) n).head b=0) (tb : (run D.machine (D.initial x) n).tape b=RawWriter.sourceCell y) :
    ∃t≤n+1+fee q.1 y.1,let C:=run (joined D a b diff).machine ((joined D a b diff).initial x) t
      (joined D a b diff).stopped C ∧ C.head (destination D a b diff)=0 ∧
        C.tape (destination D a b diff)=RawWriter.sourceCell (Fields.word (Tagged.pairWord (Fields.bits q) (Fields.bits y))) := by
  let E:=extended D 1
  let T:=layout a b diff
  let V:=Placement.machine T (Layout.refl 2) machine
  let C:=run E.machine (E.initial x) n
  let S:=Sequential.transfer (glyph 0) C
  let Z:=run V S (fee q.1 y.1)
  have left : E.stopped C := by
    apply (stopped_exact (leftLayout D.k 1) _ _ _).mpr
    rw [show C=run (Placement.machine (leftLayout D.k 1) (Layout.refl 2) D.machine) (E.initial x) n from rfl,
      run_exact,extended_start];exact done
  have start_ := entry D a b diff x q y n ha ta hb tb
  obtain ⟨ends,halt⟩:=complete (Fields.bits q) (Fields.bits y)
  simp only [Fields.bits,List.length_ofFn] at ends
  have seen : restrict T (Layout.refl 2) Z=finish (Fields.bits q) (Fields.bits y) :=
    (Placement.run_exact ..).trans ((congrArg (fun m=>run machine m (fee q.1 y.1)) start_).trans ends)
  have right := (stopped_exact T (Layout.refl 2) machine Z).mpr (by rw [seen];exact halt)
  obtain ⟨t,price,stop,path⟩:=stopped_composition E.machine V (glyph 0) (fun _=>false) (E.initial x) n (fee q.1 y.1) left right
  refine ⟨t,price,stop,?_,?_⟩
  · change (run (Sequential.machine E.machine V (glyph 0)) (leftState (fun _=>false) (E.initial x)) t).head _=_
    rw [path]
    exact congrArg (fun m : Config 6 3 2=>m.head 2) seen
  · change (run (Sequential.machine E.machine V (glyph 0)) (leftState (fun _=>false) (E.initial x)) t).tape _=_
    rw [path]
    have tape := congrArg (fun m : Config 6 3 2=>m.tape 2) seen
    exact tape.trans (funext (fun z=>funext (fun h=>output_cells _ z h)))

def pack (D : Decider) (out : Fin D.k) := joined (withSource D) (value D out) (saved D) (Ne.symm (saved_ne D out))
def port (D : Decider) (out : Fin D.k) : Fin (pack D out).k := Fin.last (withSource D).k
def combined (f : Input→Input) (x : Input) := Fields.word (Tagged.pairWord (Fields.bits (f x)) (Fields.bits x))
def cost (P B : ℕ→ℕ) (n : ℕ) := (3*n+5+1+P n)+1+fee (B n) n

theorem packed (D : Decider) (out : Fin D.k) (f : Input→Input) (P B : ℕ→ℕ)
    (printer : PrintsWithin D out f P) (bound : ∀x,(f x).1≤B x.1) :
    PrintsWithin (pack D out) (port D out) (combined f) (cost P B) := by
  intro x
  obtain ⟨n,le,done,head,ta,hb,tb⟩:=both D out f P printer x
  obtain ⟨t,lt,stop,origin,wrote⟩:=collected (withSource D) (value D out) (saved D) (Ne.symm (saved_ne D out)) x (f x) x n done head ta hb tb
  refine ⟨t,?_,stop,origin,fun z b=>congrArg (fun m=>m z b) wrote⟩
  unfold cost fee
  unfold fee at lt
  have h:=Nat.mul_le_mul_left 5 (bound x)
  omega

theorem polynomial {P B : ℕ→ℕ} (p : PolyBound P) (b : PolyBound B) : PolyBound (cost P B) := by
  unfold cost fee
  repeat' first | assumption | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul

end Paper7.CircuitLanguages.Preparation.PairMedia
#print axioms Paper7.CircuitLanguages.Preparation.PairMedia.packed
