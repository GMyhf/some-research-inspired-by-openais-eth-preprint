import Paper7.NormalBarrierQuotientWalshFlagProcessor
import Paper7.NormalBarrierQuotientWalshDegreeReader
import Paper7.NormalBarrierQuotientWalshPeriodMass
import Paper7.NormalBarrierQuotientWalshCountFlags
import Paper7.NormalBarrierQuotientParallelFiles
import Paper7.NormalBarrierQuotientWalshOriginal

/-! From one Boolean packet, compute its Fourier support, construct the
second packet by physical copying, run the second transform, and count
the actual period flags.  All subcalls use ordinary standard files. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.ScoreMachine
open WordSimulation.MultiTape QuadraticVerifier CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl Loader PeriodTest

def first := binary (flagProcessor false)
def firstPort : Fin first.k := flagPort false
def second := binary (flagProcessor true)
def secondPort : Fin second.k := flagPort true
def packer := ParallelFiles.device DegreeReader.device DegreeReader.port first firstPort
def packPort : Fin packer.k := ParallelFiles.port DegreeReader.device DegreeReader.port first firstPort
def marker := call packer packPort second
def markPort : Fin marker.k := Preparation.slot packPort secondPort
def device := call marker markPort FlagCount.device
def port : Fin device.k := Preparation.slot markPort FlagCount.port

def packCost (k : ℕ) := 3*(begin_ k+2^k)+8+(2*k+5)+flagBudget k+PairMedia.fee k (2^k)
def markCost (k : ℕ) := packCost k+1+flagBudget k
def price (k : ℕ) := markCost k+1+2^k*CountCompiler.Sharp.foldCost k

theorem packed (h : X k → Bool) :
    ∃ t ≤ packCost k, FileCall.Returns packer packPort (source h) (source (support h)) t (packCost k) := by
  let xs := (cube k).map h
  let ys := (cube k).map (support h)
  have lx : xs.length=2^k := (List.length_map ..).trans (cube_size k)
  have ly : ys.length=2^k := (List.length_map ..).trans (cube_size k)
  obtain ⟨u,cu,hdr⟩ := DegreeReader.file k xs
  obtain ⟨v,cv,scanned⟩ := delivered false h
  rw [CheckWords.support_file] at scanned
  obtain ⟨j,cj,joined_⟩ := ParallelFiles.both DegreeReader.device DegreeReader.port first firstPort (source h)
    (Fields.word (Files.tally k)) (Fields.word ys) u v _ _ hdr scanned
  have charged : 3*(source h).1+8+u+v+PairMedia.fee (Fields.word (Files.tally k)).1 (Fields.word ys).1≤packCost k := by
    change 3*(packet k xs).length+8+u+v+PairMedia.fee (Files.tally k).length ys.length≤packCost k
    rw [packet_len,lx,show (Files.tally k).length=k from List.length_replicate,ly]
    dsimp only [packCost];omega
  have target : Fields.word (Relativized.Counter.Tagged.pairWord (Fields.bits (Fields.word (Files.tally k)))
      (Fields.bits (Fields.word ys))) = source (support h) := by
    simp only [Fields.bits_word,source,packet_eq];rfl
  rw [target] at joined_
  exact ⟨j,cj.trans charged,Files.space_mono joined_ charged⟩

theorem periods (h : X k → Bool) :
    ∃ t ≤ markCost k, FileCall.Returns marker markPort (source h) (Fields.word (marks h)) t (markCost k) := by
  obtain ⟨u,cu,l⟩ := packed h
  obtain ⟨v,cv,r⟩ := delivered true (support h)
  rw [CheckWords.periods_file] at r
  obtain ⟨j,cj,yes⟩ := FileCall.executed packer packPort second secondPort _ _ _ u v _ _ l r
  exact ⟨j,by dsimp only [markCost];omega,Files.space_mono yes (by dsimp only [markCost];omega)⟩

theorem run_score (h : X k → Bool) :
    ∃ t ≤ price k, FileCall.Returns device port (source h) (Fields.word (score h)) t (price k) := by
  obtain ⟨u,cu,l⟩ := periods h
  have len : (marks h).length=2^k := (List.length_map ..).trans (cube_size k)
  obtain ⟨v,cv,r⟩ := FlagCount.file (marks h) k len
  obtain ⟨j,cj,yes⟩ := FileCall.executed marker markPort FlagCount.device FlagCount.port _ _ _ u v _ _ l r
  change v≤2^k*CountCompiler.Sharp.foldCost k at cv
  exact ⟨j,by dsimp only [price];omega,Files.space_mono yes (by dsimp only [price];omega)⟩

theorem budget (k : ℕ) : price k ≤ 2^k*(400*(k+2)^2+300) := by
  let q := 2^k
  have ft := transform_price k
  change Loader.budget k ≤ q*(40*(k+1)^2+60) at ft
  have short := Nat.le_mul_of_pos_left (20*k+60) (Nat.two_pow_pos k)
  change 20*k+60≤q*(20*k+60) at short
  dsimp only [price,markCost,packCost,begin_,PairMedia.fee,flagBudget,CheckWords.readCost,
    CheckWords.finalCost,CheckWords.price,CountCompiler.Sharp.foldCost]
  change 3*(2*k+1+q)+8+(2*k+5)+(Loader.budget k+1+(q*(2*(k+1)+2)+1+1+(q+2)))+
    (5*k+2*q+6)+1+(Loader.budget k+1+(q*(2*(k+1)+2)+1+1+(q+2)))+1+
    q*(200*(k+2)^2+2*k+12)≤q*(400*(k+2)^2+300)
  nlinarith only [ft,short,Nat.zero_le (q*k),Nat.zero_le (q*k*k),Nat.zero_le q]

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.ScoreMachine

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.ScoreMachine.run_score
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.ScoreMachine.budget
