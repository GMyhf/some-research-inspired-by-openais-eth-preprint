import Paper7.NormalBarrierSparseWalshCITapeSeedProduct
import Paper7.NormalBarrierSparseWalshCIBinaryPower
import Paper7.NormalBarrierQuotientWordRows
import Paper7.NativeBinaryIntegerCodec

/-! A single ordinary machine exponentiates an arbitrary packed
element modulo the supplied monic polynomial. The supplied exponent
is a binary string, the loop consumes its actual bits from the left,
and leading zeroes and the empty exponent are supported. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis BinaryModulus
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Condenser NativeJetBinaryPower

def advance (g v x:Row (d+1)) (b:Bool) : Row (d+1) :=
  let y:=(multiply g x x).1
  if b then (multiply g y v).1 else y

def value (g v:Row (d+1)) (xs:Word) := xs.foldl (advance g v) (oneWord d)

theorem power_value (g v:Row (d+1)) (xs:Word) : decode g (value g v xs)=(decode g v)^(exponent xs) := by
  induction xs using List.reverseRecOn with
  | nil=>simp [value,decode,one_word,exponent_empty]
  | append_singleton xs b ih=>
    change decode g ((xs++[b]).foldl (advance g v) (oneWord d))=_
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,exponent_snoc]
    change decode g (advance g v (value g v xs) b)=_
    cases b <;> simp only [advance,if_false,if_true,Bool.false_eq_true,(multiply_exact ..).1,ih]
    · simp only [Nat.add_zero,two_mul (exponent xs),pow_add]
    · rw [pow_succ,two_mul,pow_add]

structure Power_ where
  d:ℕ
  g:Row (d+1)
  v:Row (d+1)
  bs:Word

def sourceP (p:Power_) := Files.pair (RawTape.bits p.g) (Files.pair (RawTape.bits p.v) p.bs)
def statesP (p:Power_) (j:ℕ) :=
  Files.pair (RawTape.bits p.g) (Files.pair (RawTape.bits p.v) (RawTape.bits (value p.g p.v (p.bs.take j))))
def listP (p:Power_) := p.bs.map List.singleton
def atP (p:FoldFiles.Live listP) := value p.1.g p.1.v (p.1.bs.take p.2.val)

theorem bits_unit (d:ℕ) : RawTape.bits (oneWord d)=ShiftVector.bytes (unit (0:Fin (d+1))) := by
  simp [RawTape.bits,oneWord,ShiftVector.bytes,entry_packed]

theorem head_frames (xs:Word) : FoldFiles.frames (xs.map List.singleton)=xs.flatMap (fun b=>[true,false,b]) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,FoldFiles.frames,ih,List.flatMap_cons];rfl

theorem power_step : Computes (FoldFiles.ask listP statesP) (FoldFiles.got listP statesP) := by
  let live:=FoldFiles.Live listP
  let s:=FoldFiles.ask listP statesP
  let current:=fun z:live=>statesP z.1 z.2.val
  let head_:=fun z:live=>(listP z.1)[z.2.val]
  let g:=fun z:live=>RawTape.bits z.1.g
  let v:=fun z:live=>RawTape.bits z.1.v
  let x:=fun z:live=>RawTape.bits (atP z)
  let good:=fun z:live=>z.1.bs[z.2.val]'(by simpa only [listP,List.length_map] using z.2.isLt)
  have mark:Prints s (fun z=>[good z]):=(fst_ head_ current).congr (by intro z;simp [head_,listP,good,List.singleton])
  have carry:Prints s (fun z=>Files.pair (g z) (Files.pair (v z) (x z))):=snd_ head_ current
  have gg:=carry.first;have vv:=carry.second.first;have xx:=carry.second.second
  have sq:=mult gg xx xx
  have prod:=mult gg sq vv
  have ss:=NativeDfsLeaf.MaskFile.choose mark prod sq
  apply (gg.both (vv.both ss)).computes.congr;intro z
  have hz:z.2.val<z.1.bs.length:=by simpa only [listP,List.length_map] using z.2.isLt
  have st:value z.1.g z.1.v (z.1.bs.take (z.2.val+1))=advance z.1.g z.1.v (atP z) (good z):=by
    simp only [value,atP,good,List.take_succ_eq_append_getElem hz,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change Files.pair (g z) (Files.pair (v z) _)=Files.pair (g z) (Files.pair (v z) (RawTape.bits (value _ _ _)))
  rw [st];cases good z <;> rfl

theorem power_file : Computes sourceP (fun p=>RawTape.bits (value p.g p.v p.bs)) := by
  let g:=fun p:Power_=>RawTape.bits p.g
  let v:=fun p:Power_=>RawTape.bits p.v
  let xs:=Power_.bs
  have hdr:Prints sourceP (fun p=>Files.pair (g p) (Files.pair (v p) (xs p))):=copy sourceP
  have gg:=hdr.first;have vv:=hdr.second.first;have bs:=hdr.second.second
  have dim:Prints sourceP (fun p=>tally (p.d+1)):=gg.length_.congr (fun p=>congrArg tally (RawTape.bits_length p.g))
  have one:Prints sourceP (fun p=>RawTape.bits (oneWord p.d)):= (WordRows.unit_file (fun p:Power_=>(0:Fin (p.d+1)))
    dim (constant sourceP [])).congr (fun p=>(bits_unit p.d).symm)
  have framed:Prints sourceP (fun p=>FoldFiles.frames (listP p)):=
    (bs.then_ (substitute xs (fun b=>[true,false,b]))).congr (fun p=>(head_frames p.bs).symm)
  have init:Computes sourceP (FoldFiles.base listP statesP):=(framed.both (gg.both (vv.both one))).computes
  have repeat_:=FoldFiles.polynomial listP statesP power_step 1 1 (by
    intro p j _
    change (Files.pair _ (Files.pair _ (RawTape.bits (value _ _ _)))).length≤1*((Files.pair _ (Files.pair _ (Files.pair _ (RawTape.bits (value _ _ _))))).length+1)^1
    simp only [NativeDfsLeaf.Product.pair_size,RawTape.bits_length,one_mul,pow_one];omega)
  have done_:Computes sourceP (fun p=>Files.pair (g p) (Files.pair (v p) (RawTape.bits (value p.g p.v p.bs)))) :=
    (init.then_ repeat_).congr (by intro p;simp [statesP,listP,g,v])
  exact done_.second.second

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.power_file
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.power_value

