import Paper7.CircuitLanguagePairReturn
import Paper7.CircuitLanguagePhysicalFork

/-! Mount two arbitrary distinct computed tapes and one genuinely
blank tape onto the fixed pair writer. Its output does not alias
either input, including when a transducer reuses its own input tape. -/
namespace Paper7.CircuitLanguages.Preparation.PairMedia
open Relativized Counter WordSimulation.MultiTape Placement ReductionLanguages

def location (a b : Fin k) (i : Fin 3) : Fin (k+1) :=
  if i=0 then a.castSucc else if i=1 then b.castSucc else Fin.last k

theorem injective (a b : Fin k) (diff : a≠b) : Function.Injective (location a b) := by
  have al : a.castSucc≠Fin.last k := Fin.ne_of_lt (Fin.castSucc_lt_last a)
  have bl : b.castSucc≠Fin.last k := Fin.ne_of_lt (Fin.castSucc_lt_last b)
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all +decide [location,Ne.symm diff,Ne.symm al,Ne.symm bl]

def layout (a b : Fin k) (diff : a≠b) := injectLayout (location a b) (injective a b diff)

def joined (D : Decider) (a b : Fin D.k) (diff : a≠b) := pipe (extended D 1)
  (Placement.machine (layout a b diff) (Layout.refl 2) machine) (glyph 0) 0

def destination (D : Decider) (a b : Fin D.k) (diff : a≠b) : Fin (joined D a b diff).k := Fin.last D.k

theorem entry (D : Decider) (a b : Fin D.k) (diff : a≠b) (x q y : Input) (n : ℕ)
    (ha : (run D.machine (D.initial x) n).head a=0) (ta : (run D.machine (D.initial x) n).tape a=RawWriter.sourceCell q)
    (hb : (run D.machine (D.initial x) n).head b=0) (tb : (run D.machine (D.initial x) n).tape b=RawWriter.sourceCell y) :
    let C:=run (extended D 1).machine ((extended D 1).initial x) n
    restrict (layout a b diff) (Layout.refl 2) (Sequential.transfer (glyph 0) C)=start (Fields.bits q) (Fields.bits y) := by
  let E := extended D 1
  let C := run E.machine (E.initial x) n
  have seen : restrict (leftLayout D.k 1) (Layout.refl 2) C=run D.machine (D.initial x) n :=
    (Placement.run_exact ..).trans (congrArg (fun s=>run D.machine s n) (extended_start D 1 x))
  have fresh := extra_blank D 1 x n (0:Fin 1) (Nat.zero_le a.val |>.trans_lt a.isLt)
  have ah : C.head a.castSucc=0 := (congrArg (fun m : Config D.q D.k 2=>m.head a) seen).trans ha
  have bh : C.head b.castSucc=0 := (congrArg (fun m : Config D.q D.k 2=>m.head b) seen).trans hb
  have aw : C.tape a.castSucc=RawWriter.sourceCell q := (congrArg (fun m : Config D.q D.k 2=>m.tape a) seen).trans ta
  have bw : C.tape b.castSucc=RawWriter.sourceCell y := (congrArg (fun m : Config D.q D.k 2=>m.tape b) seen).trans tb
  apply config_ext
  · rfl
  · funext i
    change C.head (location a b i)=heads 0 0 0 i
    fin_cases i
    · exact ah
    · exact bh
    · exact fresh.1
  · funext i z h
    change C.tape (location a b i) z h=media (Fields.bits q) (Fields.bits y) [] i z h
    fin_cases i
    · change C.tape a.castSucc z h=RawWriter.sourceCell (Fields.word (Fields.bits q)) z h
      rw [Fields.word_bits,aw]
    · change C.tape b.castSucc z h=RawWriter.sourceCell (Fields.word (Fields.bits y)) z h
      rw [Fields.word_bits,bw]
    · exact fresh.2 z h

end Paper7.CircuitLanguages.Preparation.PairMedia
#print axioms Paper7.CircuitLanguages.Preparation.PairMedia.entry
