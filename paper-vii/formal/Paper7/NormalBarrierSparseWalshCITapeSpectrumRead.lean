import Paper7.NormalBarrierSparseWalshCITapeSpectrumBank
import Paper7.NativeBinaryPaddedCodec

/-! The actual binary output of each nonadaptive channel can be read
at a specified subtransform coordinate. Its two's-complement integer,
including the positive half-modulus, determines the exact unmasked
and bit-selected observations used by every sparse recovery round. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeRead
open QuadraticVerifier QuotientRecovery TraceSlices FastWalsh WalshTape Storage Condenser

def read_ (k : ℕ) (bs : List Bool) (i : ℕ) : ℤ :=
  (NativeJetBinaryPower.exponent (((bs.drop (i*k)).take k).reverse):FinitePrecision.Word k).valMinAbs

theorem slice (k : ℕ) (zs : List ℤ) (i : ℕ) (pre : i<zs.length) :
    ((TapeCoefficient.payload k zs).drop (i*k)).take k=NativeBinary.encode k (zs[i]:FinitePrecision.Word k) := by
  induction zs generalizing i with
  | nil=>simp at pre
  | cons z zs ih=>
    let word:=NativeBinary.encode k (z:FinitePrecision.Word k)
    have len:word.length=k:=NativeBinary.encode_length _
    change (((word++TapeCoefficient.payload k zs).drop (i*k)).take k)=_
    cases i with
    | zero=>simp only [Nat.zero_mul,List.drop_zero,List.getElem_cons_zero];exact List.take_left' len
    | succ i=>
      rw [Nat.succ_mul,Nat.add_comm (i*k) k,←List.drop_drop,List.drop_left' len]
      exact ih i (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using pre)

theorem encoded (k : ℕ) (zs : List ℤ) (i : ℕ) (pre:i<zs.length) :
    read_ k (TapeCoefficient.payload k zs) i=(zs[i]:FinitePrecision.Word k).valMinAbs := by
  rw [read_,slice k zs i pre,NativeBinary.encode,NativeJetBinaryPower.padded_exact _ _ (ZMod.val_lt _),ZMod.natCast_zmod_val]

theorem frequency (h:X b→Bool) (i:ℕ) (live:i<2^b) :
    read_ (b+1) (TapeCoefficient.file h) i=coefficient (indicator h) (Coordinates.big b i) := by
  let zs:=(cube b).map (coefficient (indicator h))
  have n:i<zs.length:=by simpa only [zs,List.length_map,cube_size] using live
  rw [TapeCoefficient.file,encoded _ _ _ n]
  simp only [zs,Coordinates.cube_order,List.getElem_map,List.getElem_range,TapeCoefficient.decode]

def sample (C:X w→Bool) (M : Blocks w m d) (f:Option (Fin w)) :=
  TapeCoefficient.file (fun a=>C (matrixAddress M f a))

def observation (C:X w→Bool) (M:Blocks w m d) (f:Option (Fin w)) (i:ℕ) : ℤ :=
  let b:=m*d
  let raw:=fun flag=>read_ (b+1) (sample C M flag) i
  match f with
  | none=>(2:ℤ)^w*raw none/(2:ℤ)^b
  | some j=>(2:ℤ)^w*(raw none-raw (some j))/(2*(2:ℤ)^b)

theorem observation_exact (C:X w→Bool) (M:Blocks w m d) (f:Option (Fin w)) (i:ℕ) (live:i<2^(m*d)) :
    observation C M f i=Decoding.observed (fun (_:Fin 1) (x:X w)=>matrix M x) (walsh C) 0 f (Coordinates.big _ i) := by
  let H:=fun _:Fin 1=>matrix M
  let x:=Coordinates.big (m*d) i
  have val_ (f:Option (Fin w)) : read_ (m*d+1) (sample C M f) i=
      coefficient (fun a=>indicator C (address (matrix M) f a)) x := by
    rw [sample,frequency _ _ live]
    simp only [address_exact,x];rfl
  have scaled:=congrFun (TapeMeasure.coefficient_exact C H (0,f)) x
  rw [←Decoding.sensed C H];unfold Decoding.sense
  cases f with
  | none=>
    simp only [observation,val_,computed]
    simp only [TapeMeasure.inputs,TapeMeasure.scaled,difference,(sample_exact ..).1,coefficient,H,
      mul_assoc,←Finset.mul_sum] at scaled
    exact congrArg (fun z:ℤ=>z/2^(m*d)) scaled
  | some j=>
    simp only [observation,val_,computed]
    simp only [TapeMeasure.inputs,TapeMeasure.scaled,difference,(sample_exact ..).1,coefficient,H,
      mul_assoc,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum] at scaled
    exact congrArg (fun z:ℤ=>z/(2*2^(m*d))) scaled

end Paper7.NormalBarrier.SparseWalshCI.TapeRead
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeRead.observation_exact

