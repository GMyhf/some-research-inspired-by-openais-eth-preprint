import Paper7.AL2IndexedArithmetic
import Paper7.NormalBarrierTracePhysicalCompare
import Paper7.NativeDfsFileSplit
import Paper7.NativeDfsFilePartition

/-! Measured residue fields, including an empty demanded result.
The promise tests read the discarded low bits and the first unit bit. -/
noncomputable section
namespace Paper7.EffectivePrecision.Indexed
open NativeDfsControl NativeDfsControl.Files NativeBinary
open RegionHierarchy.Square.Arithmetic (bits length_bits)
open NormalBarrier.BinaryModulus.Physical

theorem split_residue {α:Type} (s:α→Files.Word) (a h x:α→ℕ)
    (n:Prints s (fun i=>tally (a i))) (word:Prints s (fun i=>bits (a i+h i) (x i))):
    Prints s (fun i=>pair (bits (a i) (x i)) (bits (h i) (x i/2^a i))):=by
  let lo:=fun i=>bits (a i) (x i);let hi:=fun i=>bits (h i) (x i/2^a i)
  have joined:Prints s (fun i=>lo i++hi i):=word.congr (fun i=>NativeBinaryGeometrySplit.low_split ..)
  exact (n.both joined).then_ (splitAt_ lo hi (fun i=>tally (a i)) (by
    intro i;simp only [tally,List.length_replicate,lo,length_bits]))

theorem pad_residue {α:Type} (s:α→Files.Word) (h b x:α→ℕ) (le_:∀i,b i≤h i)
    (n:Prints s (fun i=>tally (h i))) (word:Prints s (fun i=>bits (b i) (x i))):
    Prints s (fun i=>bits (h i) (trim (b i) (x i))):=by
  have z:Prints s (fun i=>tally (h i-b i)):=((n.both word).then_ (difference _ _)).congr (fun i=>by
    simp only [tally,List.length_replicate,length_bits])
  apply (word.append (Slice.zeros z)).congr;intro i
  have size:b i+(h i-b i)=h i:=Nat.add_sub_of_le (le_ i)
  conv_rhs=>rw [←size]
  simp only [bits,NativeDfsLeaf.MaskFile.mask]
  rw [NativeBinaryGeometrySplit.low_split,show trim (b i) (x i)/2^b i=0 from
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),trim,low_mod]

def oddOK (h x:ℕ):Bool:=decide (h=0 ∨ Odd x)

theorem odd_test {α:Type} (s:α→Files.Word) (h x:α→ℕ) (word:Prints s (fun i=>bits (h i) (x i))):
    Prints s (fun i=>[oddOK (h i) (x i)]):=by
  let tail:=fun i=>(bits (h i) (x i)++[true]).drop 1
  have joined:Prints s (fun i=>oddOK (h i) (x i)::tail i):=by
    apply (word.append (constant _ [true])).congr;intro i
    dsimp only [tail]
    cases w:h i with
    | zero=>simp [bits,BitStream.low,oddOK]
    | succ k=>simp [bits,BitStream.low,oddOK,Nat.odd_iff]
  exact joined.then_ (NativeDfsLeaf.MaskFile.takeBit _ _)

theorem divisible {α:Type} (s:α→Files.Word) (a x:α→ℕ)
    (word:Prints s (fun i=>bits (a i) (x i))):
    Prints s (fun i=>[decide (2^a i∣x i)]):=by
  let r:=fun i=>x i%2^a i
  have residue:Prints s (fun i=>bits (a i) (r i)):=word.congr (fun i=>(low_mod ..).symm)
  have n:Prints s (fun i=>tally (a i)):=word.length_.congr (fun i=>congrArg tally (length_bits ..))
  have cmp:=Voting.equal_words s a r (fun _=>0) residue (Slice.zeros n) (fun i=>⟨Nat.mod_lt _ (Nat.two_pow_pos _),Nat.two_pow_pos _⟩)
  apply cmp.congr;intro i;simp only [r,Nat.dvd_iff_mod_eq_zero]

theorem both_tests {α:Type} {s:α→Files.Word} {p q:α→Bool}
    (l:Prints s (fun i=>[p i])) (r:Prints s (fun i=>[q i])):
    Prints s (fun i=>[p i && q i]):=by
  apply (NativeDfsLeaf.MaskFile.choose l r (constant s [false])).congr;intro i
  cases p i <;> rfl
end Paper7.EffectivePrecision.Indexed
#print axioms Paper7.EffectivePrecision.Indexed.pad_residue
#print axioms Paper7.EffectivePrecision.Indexed.odd_test
#print axioms Paper7.EffectivePrecision.Indexed.divisible
