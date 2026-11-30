import Paper7.NormalBarrierBinaryPathEntry
import Paper7.NormalBarrierFieldPreprocessing
import Paper7.NativeValueCNFHeader
import Paper7.QuadraticVerifierPhysicalPolicyDigits
import Paper7.CircuitBlocksDeployedReversal

/-! Decode the actual little-endian incident state word. Its numerical
value is below twice the chosen extension degree, so unary addressing
and the ordinary one-time modulus search are both polynomial. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath
open StatePath LiteralBasis QuadraticVerifier BinaryModulus NativeBinary
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
attribute [local irreducible] Prints Computes

theorem bits_rank {b:ℕ} (x:State b) (i:Fin b):(rank_ x).testBit i.val=x i:=by
  induction b with
  | zero=>exact Fin.elim0 i
  | succ b ih=>
    let xs:=fun j:Fin b=>x j.succ
    have h:rank_ x=(if x 0 then 1 else 0)+2*rank_ xs:=Isolation.digits_cons x
    have div:rank_ x/2=rank_ xs:=by rw [h];cases x 0 <;>simp;omega
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [Fin.val_zero,Nat.testBit_zero,h];cases x 0 <;>simp
    · rw [Fin.val_succ,Nat.testBit_succ,div];exact ih xs j

theorem mask_rank {b:ℕ} (x:State b):mask b (rank_ x)=List.ofFn x:=by
  rw [mask,low_digits];exact congrArg List.ofFn (funext (bits_rank x))
theorem number_word {b:ℕ} (s:State b):BinaryIndex.value (List.ofFn s).reverse=rank_ s:=by
  rw [←mask_rank,mask,rank_,binary_field _ _ (Isolation.digits_lt s),BinaryIndex.field_val _ _ (Isolation.digits_lt s)]
theorem rank_file {α:Type} {src:α→Word} {w:α→ℕ} (s:(x:α)→State (bundleBits (w x)))
    (given_:Prints src (fun x=>List.ofFn (s x))) (size:Prints src (fun x=>tally (degree (w x)))):
    Prints src (fun x=>tally (rank_ (s x))):=by
  let original:=fun x=>List.ofFn (s x)
  let reverse:=fun x=>(original x).reverse
  have bits:Prints src reverse:=given_.then_ (CircuitBlocks.Boundary.Deployment.reverse_file.reindex original)
  have cap:=CNFPad.bounded_number src reverse (fun x=>degree (w x)+degree (w x)) bits (size.tallyAdd size) (by
    intro x;change BinaryIndex.value (List.ofFn (s x)).reverse≤_;rw [number_word]
    have a:=Isolation.digits_lt (s x);have b:=address_space (w x);change rank_ (s x)<_ at a;change rank_ (s x)≤degree (w x)+degree (w x);omega)
  exact cap.congr (fun x=>congrArg tally (number_word (s x)))
def parameter (w:ℕ):FieldParameters.Input:=⟨1,w⟩
theorem chosen_degree (w:ℕ):(parameter w).e=degree w:=by
  simp [parameter,FieldParameters.Input.e,FieldParameters.degree,degree,max_comm]
theorem degreeBytes:Prints tally (fun w=>tally (degree w)):=by
  have src:Prints tally (FieldParameters.Input.source∘parameter):=(constant tally (tally 1)).both (copy tally)
  exact (src.then_ (FieldParameters.degree_file.reindex parameter)).congr (fun w=>congrArg tally (chosen_degree w))
theorem modulusBytes:Prints tally (fun w=>RawTape.bits (FieldModulus.coefficients (n w))):=by
  have src:Prints tally (FieldParameters.Input.source∘parameter):=(constant tally (tally 1)).both (copy tally)
  apply (src.then_ (FieldParameters.preprocessing.reindex parameter)).congr;intro w
  change FieldModulus.file ((parameter w).e-1)=_
  rw [chosen_degree]
  exact (BinaryModulus.Physical.ModulusScan.Search.packed_bits (n w+1) (FieldModulus.index (n w))).symm
end Paper7.NormalBarrier.BinaryPath
#print axioms Paper7.NormalBarrier.BinaryPath.rank_file
#print axioms Paper7.NormalBarrier.BinaryPath.modulusBytes
