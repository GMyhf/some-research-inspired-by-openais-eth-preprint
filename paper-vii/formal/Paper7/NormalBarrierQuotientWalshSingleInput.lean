import Paper7.NormalBarrierQuotientWalshLoadRun
import Paper7.NormalBarrierQuotientWalshBooleanWords

/-! A standard two-track binary input is decoded and transformed by one
fixed machine. Both arithmetic banks, the work bank, and the actual
counter are identified at the halt of that same execution. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def fft : Processor := ⟨_,Repeat.device Files.reusable,Fin.snoc Files.reusable.entry_ false⟩
def source (h : X k → Bool) := Fields.word (packet k ((cube k).map h))
def finish_ (h : X k → Bool) := Repeat.frame false (Files.media
  (Files.dup (IntegerFile.pack (k+1) ((cube k).map (FastWalsh.coefficient (indicator h))))) Files.reusable.entry_) k (Repeat.tickets k)
def budget (k : ℕ) := cost k (2^k)+1+k*(16*(2^k*(k+1))+18)

theorem raw_transform (h : X k → Bool) :
    let M := binary fft
    let I := M.initial (source h)
    ∃ t ≤ budget k, ∃ s : Config fft.q 5 4,
      run M.machine I t = TrackPairs.media (b:=2) (Sequential.rightState (ctrl 6) s) ∧
      M.stopped (run M.machine I t) ∧ Placement.restrict (tail_ 4) (.refl 4) s=finish_ h ∧
      Contained M.machine I t (budget k) := by
  let xs := (cube k).map h
  let init := data fft (encoded k xs) k
  have prepared : init = Repeat.frame false (Files.media (Files.dup (IntegerFile.pack (k+1) (table [indicator h])))
      Files.reusable.entry_) 0 (Repeat.tickets k) := by
    dsimp only [init,xs];rw [indicator_file]
    apply Config.mk.injEq .. |>.mpr
    refine ⟨rfl,?_,rfl⟩
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [Files.media,Files.dup,Fin.snoc_last,Fin.snoc_castSucc]
  obtain ⟨v,ct,ran,term,_⟩ := Repeat.transform h
  have backend : run fft.machine init v=finish_ h := by rw [prepared]; exact ran
  obtain ⟨t,lt,s,whole,done_,visible⟩ := execute fft k xs v (finish_ h) backend term
  let M := binary fft
  let I := M.initial (source h)
  have len : xs.length=2^k := (List.length_map ..).trans (WalshTape.cube_size k)
  rw [len] at lt
  have pay : t≤budget k := by dsimp only [budget];omega
  refine ⟨t,pay,s,whole,done_,visible,?_⟩
  intro j hj i
  have bounds := reach M.machine I j i
  change 0-(j:ℤ)≤_ ∧ _≤0+(j:ℤ) at bounds
  change -(budget k:ℤ)≤(run M.machine I j).head i ∧ (run M.machine I j).head i≤(budget k:ℤ)
  exact ⟨by omega,by omega⟩

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader.raw_transform
