import Paper7.QuantumKernelRadixValue
import Paper7.NativeDfsParameterTuple
import Paper7.CircuitBlocksD2MonomialPrinter
import Paper7.NativeBinaryPaddedCodec

/-! A root-local request carries its prime and the public radix on the
actual descriptor. The returned scalar is sent, including its true
sign and every magnitude bit, to the ordinary prime-monomial machine. -/
noncomputable section
namespace Paper7.QuantumKernelPrime
open NativeBinary QuantumKernelRequest QuantumKernelRadix QuantumLocalArchive NativeDfsControl.Files
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitBlocks.Boundary
structure Parameters where
  b:ℕ
  p:ℕ
  ell:ℕ
  prime:ℕ
def Parameters.fields (g:Parameters):Fin 4→ℕ:=![g.b,g.p,g.ell,g.prime]
def descriptor (s:Bool) (g:Parameters) (i:Source):=pair (tuple g.fields) (archive s i)
structure Visit (s:Bool) extends Local s where
  params:Parameters
  sameB:params.b=b
  valid:params.prime.Prime
def Visit.source (u:Visit s):=pair (descriptor s u.params u.q.i)
  (pair (CircuitEncoding.Code.field u.q.width u.q.address.val) (u.q.spins (!u.q.isLeft)))
theorem head (s:Bool) (j:Fin 4):Prints (Visit.source (s:=s)) (fun u=>tally (u.params.fields j)):=
  (copy (Visit.source (s:=s))).first.first.then_ (tuple_field (fun u:Visit s=>u.params.fields) j)
theorem plain (s:Bool):Prints (Visit.source (s:=s)) (fun u=>u.toLocal.file):=by
  let src:=copy (Visit.source (s:=s))
  have b:Prints (Visit.source (s:=s)) (fun u=>tally u.b):=(head s 0).congr (fun u=>congrArg tally u.sameB)
  exact b.both (src.first.second.both src.second)
def digits (k:ℕ) (z:ℤ):=(BitStream.low (k+1) z.natAbs []).reverse
theorem integer (k:ℕ) (z:ℤ) (small:z.natAbs<2^k):
    NativeJetInteger.integer (PermissionDivisionSign.neg z) (digits k z)=z:=by
  have larger:z.natAbs<2^(k+1):=small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  rw [NativeJetInteger.integer,digits,NativeJetBinaryPower.padded_exact _ _ larger]
  by_cases neg:z<0
  · simp only [PermissionDivisionSign.neg,decide_eq_true neg,if_true];exact (Int.eq_neg_natAbs_of_nonpos neg.le).symm
  · simp only [PermissionDivisionSign.neg,decide_eq_false neg];exact Int.natAbs_of_nonneg (by omega)
theorem local_file (s:Bool):Prints (Visit.source (s:=s)) (fun u=>Monomial.tensor u.params.p u.params.ell 1 u.params.prime (scalar u.toLocal)):=by
  let src:=Visit.source (s:=s);let q:=Visit.toLocal (s:=s)
  let signed:=(plain s).then_ ((returned s).reindex q)
  have width:Prints src (fun u=>tally (k (q u)+1)):=
    ((plain s).then_ (((QuantumKernelRadix.params s).2).reindex q)).tallyAdd (constant src (tally 1))
  let v:=fun u=>Monomial.params u.params.p u.params.ell 1 u.params.prime (digits (k (q u)) (scalar (q u))).length
  have args (j:Fin 5):Prints src (fun u=>tally (v u j)):=by
    fin_cases j
    · exact head s 1
    · exact head s 2
    · exact constant src (tally 1)
    · exact head s 3
    · apply width.congr;intro u;change tally (k (q u)+1)=tally (digits _ _).length
      simp [digits,BitStream.low_length]
  have source:=frame src (by decide:5≤252) v _ args signed
  obtain ⟨D,o,f,A,e,clock,corr⟩:=Monomial.source_file
  apply source.raw clock;intro u
  let k':=k (q u);let z:=scalar (q u)
  have r:=congrArg Fields.bits (corr u.params.p u.params.ell 1 u.params.prime u.valid (PermissionDivisionSign.neg z) (digits k' z))
  rw [Fields.bits_word,integer _ _ (small (q u))] at r;exact r
theorem local_space (s:Bool):Computes (Visit.source (s:=s)) (fun u=>Monomial.tensor u.params.p u.params.ell 1 u.params.prime (scalar u.toLocal)):=(local_file s).computes
#print axioms local_file
end Paper7.QuantumKernelPrime
end
