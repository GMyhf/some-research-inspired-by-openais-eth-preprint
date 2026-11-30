import Paper7.NormalBarrierQuotientWinnerWorker

/-! A single machine chooses a winning field element from the circuit and
actual modulus. Its q calls each cost q times a polynomial, using the same
q-sized scratch window throughout. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.ChooseSlice
open BinaryModulus BinaryModulus.Physical BinaryModulus.Physical.Voting SliceScore
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def finish (a : Archive) := physical a (Q_ a)
def result_ (a : Archive) := Files.pair (hdr a) (record_ a (Q_ a))

theorem first_ : Prints hdr (fun a=>physical a 0) := by
  have degree_ : Prints hdr (fun a=>tally (degree a)) := degree_file.reindex Archive.p
  have zeros := Slice.zeros degree_
  have double_ : Prints hdr (fun a=>tally (2*degree a)) := (degree_.append degree_).congr
    (fun a=>by simp only [tally,two_mul,List.replicate_add])
  exact (copy hdr).both (zeros.both (zeros.both double_.successor.successor.successor.successor))

theorem finished : Prints finish result_ := by
  let addr := fun a : Archive=>mask (degree a) (Q_ a)
  let rec_ := fun a : Archive=>record_ a (Q_ a)
  let args := fun a : Archive=>Files.pair (addr a) (rec_ a)
  exact (fst_ hdr args).both ((snd_ hdr args).then_ (snd_ addr rec_))

theorem work : ScaledRounds.Runs hdr result_ (fun a=>Q_ a*Q_ a) Q_ := by
  have size_ (a : Archive) (j : ℕ) (_ : j≤Q_ a) : (physical a j).length≤25*((hdr a).length+1)^1 := by
    have one := paid a j
    have two : degree a≤(hdr a).length := k_room a.p
    simp only [physical,record_,NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.MaskFile.size,pow_one]
    omega
  exact ScaledRounds.repeated hdr result_ Q_ Q_ Q_ physical (fun a=>Nat.two_pow_pos _) (fun a=>Nat.two_pow_pos _)
    (fun a=>Nat.two_pow_pos _) 25 1 size_ first_ finished worker

theorem outputs (a : Archive) :
    result_ a=Files.pair (hdr a) (Files.pair (mask (degree a) (winner a)) (SliceScore.score a (winner a))) := by
  have h := (least a (Q_ a) (Nat.two_pow_pos _)).2.1
  unfold result_ record_;rw [h];rfl

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.ChooseSlice

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.ChooseSlice.work
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.ChooseSlice.outputs
