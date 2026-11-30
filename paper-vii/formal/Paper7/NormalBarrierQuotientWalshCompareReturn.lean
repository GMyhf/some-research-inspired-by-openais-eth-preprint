import Paper7.NormalBarrierQuotientWalshCompareFile
import Paper7.NormalBarrierQuotientWalshLoadRun

/-! After the scan the Boolean output head actually travels back to its
origin.  Every bit including both file boundaries uses the standard
ordinary-file convention. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages

def rewind := RewindWindow.machine (k:=3) (2:Fin 3) (fun v : Fin 4 → Bool => !(v 1))
def both (same : Bool) := Sequential.machine (machine same) rewind (RewindWindow.glyph .skip)
def initial_ := Sequential.registers false (ctrl.put fresh) (RewindWindow.glyph .skip)
def readCost (k n : ℕ) := finalCost k n+1+(n+2)

theorem result_glyph (xs : List Bool) (z : ℤ) :
    result (sym none (xs.map some) z)=Loader.sourceGlyph xs z := by
  funext h
  by_cases neg : z<0
  · fin_cases h <;> simp [result,sym,Loader.sourceGlyph,RawWriter.sourceCell,neg]
  · by_cases room : z.toNat<xs.length
    all_goals fin_cases h <;> simp [result,sym,Loader.sourceGlyph,RawWriter.sourceCell,neg,Fields.word,room]

theorem input (same : Bool) (k : ℕ) (zs : List ℤ) :
    Files.media (Files.dup (IntegerFile.pack (k+1) zs)) initial_ =
    Sequential.leftState (RewindWindow.glyph .skip) (config (pass same) (tape_ k zs) (tape_ k zs) ⟨fresh,0,0,[]⟩) := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;fin_cases i <;>rfl
  · funext i z j;fin_cases i
    · rfl
    · rfl
    · change symbol.put (sym none [] z) j=result (sym none [] z) j
      simp [sym,symbol,result]

theorem returned (same : Bool) (k : ℕ) (r : ℤ) (xs : List ℤ) :
    let zs := r::xs
    let C := Files.media (Files.dup (IntegerFile.pack (k+1) zs)) initial_
    ∃ t ≤ readCost k zs.length, let R := run (both same) C t
      Repeat.fetch (both same) R=none ∧ R.head 2=0 ∧
      ∀ z, R.tape 2 z=Loader.sourceGlyph (bitmap same k zs r) z := by
  let zs := r::xs
  let F := tape_ k zs
  let flags := bitmap same k zs r
  let n := zs.length
  let C := config (pass same) F F ⟨fresh,0,0,[]⟩
  let H := config (pass same) F F ⟨stop,(n*(k+1):ℕ),0,flags.map some⟩
  have nflags : flags.length=n := List.length_map ..
  have home : H.head 2=n := congrArg (fun a : ℕ => (a:ℤ)) ((List.length_map some).trans nflags)
  have glyph (z : ℤ) : H.tape 2 z=Loader.sourceGlyph flags z := result_glyph flags z
  have body (j : ℕ) (hj : j<n) : (!(H.tape 2 (j:ℕ) 1))=false := by
    rw [glyph];change (!(RawWriter.sourceCell (Fields.word flags) j 1))=false
    have small : j<flags.length := hj.trans_le nflags.ge
    simp [RawWriter.sourceCell,Fields.word,small]
  have fence : (!(H.tape 2 (-1) 1))=true := by rw [glyph];rfl
  obtain ⟨path,term⟩ := RewindWindow.open_recover H 2 (fun v => !(v 1)) n home body fence
  obtain ⟨left_,stopped⟩ := file same k r xs
  change run (machine same) C (finalCost k n)=H at left_
  obtain ⟨t,cap,halt,eq_⟩ := Sequential.stopped_composition (machine same) rewind
    (RewindWindow.glyph .skip) (RewindWindow.glyph .skip) C (finalCost k n) (n+2)
    (by rw [left_];exact stopped) (by rw [left_];exact term)
  rw [left_] at eq_
  change run (both same) _ t=Sequential.rightState H.register (run rewind (RewindWindow.openEntry H) (n+2)) at eq_
  change run rewind (RewindWindow.openEntry H) (n+2)=_ at path
  rw [path] at eq_
  dsimp only
  rw [input same]
  refine ⟨t,cap,halt,?_,?_⟩
  · rw [eq_];rfl
  · intro z;rw [eq_];exact glyph z

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords.returned
