import Paper7.NormalBarrierSparseWalshCITapeMeasureBank
import Paper7.NormalBarrierQuotientWalshSingleInput

/-! A Boolean truth table has each signed Walsh coefficient strictly
above the negative half-modulus, including at width zero. Its
(k+1)-bit two's-complement record therefore identifies the full
integer even at the positive endpoint. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapeCoefficient
open QuadraticVerifier TraceSlices QuotientRecovery FastWalsh WalshTape FinitePrecision
open NativeBinary WordSimulation.MultiTape.Streaming CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages

def payload (n : ℕ) (zs : List ℤ) := zs.flatMap (fun z:ℤ=>encode n (z:FinitePrecision.Word n))
def dataBit (s : Digit) := s.map Prod.snd
def binaryCell (x : Option Bool) (j : Fin 2) := x.elim false (fun b=>if j.val=0 then b else true)

theorem data_tag (s : Bool) (xs : List Bool) : (Interleave.tag s xs).map dataBit=xs.map some := by
  induction xs generalizing s with | nil=>rfl | cons x xs ih=>simp only [Interleave.tag,List.map_cons,ih];rfl

theorem data_pack (n : ℕ) (zs : List ℤ) : (IntegerFile.pack n zs).map dataBit=(payload n zs).map some := by
  simp only [IntegerFile.pack,IntegerFile.entry_,payload,List.map_flatMap,data_tag]

theorem read_bit (n : ℕ) (zs : List ℤ) (z : ℤ) :
    dataBit (sym none (IntegerFile.pack n zs) z)=sym none ((payload n zs).map some) z := by
  rw [←data_pack];unfold sym
  by_cases neg:z<0
  · simp [neg,dataBit]
  · simp only [if_neg neg,List.getElem?_map]
    cases (IntegerFile.pack n zs)[z.toNat]? <;> rfl

theorem binary_cells (bs : List Bool) (z : ℤ) (i : Fin 2) :
    binaryCell (sym none (bs.map some) z) i=RawWriter.sourceCell (Fields.word bs) z i := by
  by_cases neg:z<0
  · simp [sym,binaryCell,RawWriter.sourceCell,neg]
  · by_cases room:z.toNat<bs.length
    · simp [sym,binaryCell,RawWriter.sourceCell,Fields.word,neg,room]
    · simp [sym,binaryCell,RawWriter.sourceCell,Fields.word,neg,room]

theorem decode (h : X k→Bool) (v : X k) :
    (coefficient (indicator h) v : FinitePrecision.Word (k+1)).valMinAbs=coefficient (indicator h) v := by
  classical
  let g:=fun x:X k=>indicator h x*phase (dot v x)
  have nonneg (x:X k) : 0≤g x+1 := by
    dsimp only [g,indicator,phase];split <;> split <;> norm_num
  have good : 0<g 0+1 := by
    simp only [g,dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero,phase,indicator]
    split <;> norm_num
  have sum_pos : 0<∑x:X k,(g x+1) := good.trans_le (Finset.single_le_sum (fun i _=>nonneg i) (Finset.mem_univ 0))
  have ident : ∑x:X k,(g x+1)=coefficient (indicator h) v+(2:ℤ)^k := by simp [Finset.sum_add_distrib,coefficient,g]
  rw [ident] at sum_pos
  have high:coefficient (indicator h) v≤(2:ℤ)^k:=(le_abs_self _).trans (IntegerFile.integral_bound h v)
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨rfl,?_⟩
  change -((2^(k+1):ℕ):ℤ)<coefficient (indicator h) v*2 ∧ coefficient (indicator h) v*2≤((2^(k+1):ℕ):ℤ)
  rw [show ((2^(k+1):ℕ):ℤ)=(2:ℤ)^k*2 by push_cast;ring]
  omega

end Paper7.NormalBarrier.SparseWalshCI.TapeCoefficient
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeCoefficient.decode

