import Paper7.NormalBarrierSparseWalshCITapeSeedProduct
import Paper7.NormalBarrierSparseWalshCICondenserField
import Paper7.NormalBarrierQuotientRecoveredOutput
import Paper7.MainUniformScanTests

/-! Given only the actual seed modulus and a unary seed count, compute
the deterministic noncube by cubing all field words, comparing their
packed bits and selecting the first successful candidate. The order
is the precise MSB-first enumeration in the GUV construction. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open QuadraticVerifier QuotientRecovery BinaryBasis BinaryModulus Condenser
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform MainUniform.Numbers

theorem word_bits (d:ℕ) (i:Fin (2^d)) : RawTape.bits (word d i)=CircuitEncoding.Code.field d i.val := by
  rw [RawTape.bits,word,WalshTape.Recovered.numbered_big,PermissionExposedParameterField.field_reverse _ _ i.isLt,
    NativeBinary.low_digits,NativePublicBinary.reverse_ofFn]
  apply congrArg List.ofFn;funext j
  rw [entry_packed];exact RankReduction.Physical.Walsh.character_bit d i.val j.rev

theorem raw_injective (d:ℕ) : Function.Injective (RawTape.bits (k:=d)) := by
  intro x y h
  have eq:=List.ofFn_inj.mp h
  apply Vector.ext;intro i h
  exact Triangular.bit_inj (congrFun eq ⟨i,h⟩)

theorem numbered_file {α:Type} (s:α→Word) (d:α→ℕ) (i:(x:α)→Fin (2^d x))
    (dim:N s d) (idx:N s (fun x=>(i x).val)) : Computes s (fun x=>RawTape.bits (word (d x) (i x))) := by
  let ctx:=fun x=>Files.pair (tally (d x)) (tally (i x).val)
  apply ((dim.both idx).then_ (binaryId ctx d (fun x=>(i x).val) (copy ctx).first (copy ctx).second (fun x=>(i x).isLt)).computes).congr
  intro x;exact (word_bits (d x) (i x)).symm

theorem physical_mult {α:Type} (s:α→Word) (d:α→ℕ) (g a b:(x:α)→Row (d x+1))
    (gg:Computes s (fun x=>RawTape.bits (g x))) (aa:Computes s (fun x=>RawTape.bits (a x)))
    (bb:Computes s (fun x=>RawTape.bits (b x))) :
    Computes s (fun x=>RawTape.bits (multiply (g x) (a x) (b x)).1) := by
  let ctx:=fun x=>Files.pair (RawTape.bits (g x)) (Files.pair (RawTape.bits (a x)) (RawTape.bits (b x)))
  have all_:Prints ctx ctx:=copy ctx
  exact (gg.both (aa.both bb)).then_ (mult all_.first all_.second.first all_.second.second).computes

theorem passed_file {α:Type} (s:α→Word) (d:α→ℕ) (g a:(x:α)→Row (d x+1))
    (gg:Computes s (fun x=>RawTape.bits (g x))) (aa:Computes s (fun x=>RawTape.bits (a x)))
    (deg:N s (fun x=>d x+1)) (q:N s (fun x=>2^(d x+1))) :
    Computes s (fun x=>[passed (g x) (a x)]) := by
  let row:=fun z:Σx,Fin (2^(d x+1))=>Files.pair (s z.1) (tally z.2.val)
  let old:Computes row (s∘Sigma.fst):=(copy row).computes.first
  let mask:=fun (x:α) (j:Fin (2^(d x+1)))=>decide (cubeWord (g x) (word _ j)≠a x)
  have cube_:Computes row (fun z=>RawTape.bits (cubeWord (g z.1) (word _ z.2))) := by
    let t:=fun z:Σx,Fin (2^(d x+1))=>word (d z.1+1) z.2
    have at_:=numbered_file row (fun z=>d z.1+1) Sigma.snd (old.then_ (deg.reindex Sigma.fst)) (copy row).computes.second
    have g_:=old.then_ (gg.reindex Sigma.fst)
    exact physical_mult row _ _ _ _ g_ (physical_mult row _ _ t t g_ at_ at_) at_
  have same:=MeasurementVector.equal_ cube_ (old.then_ (aa.reindex Sigma.fst))
  have bits_:Computes row (fun z=>[mask z.1 z.2]):=by
    apply (Loops.choose same (constant row [false]).computes (constant row [true]).computes).congr;intro z
    by_cases h:cubeWord (g z.1) (word _ z.2)=a z.1
    · simp [mask,h]
    · have ne:=fun hh=>h (raw_injective _ hh)
      simp [mask,h];exact ne
  apply (ScanTests.every s (fun x=>2^(d x+1)) mask q bits_).congr;intro x
  simp only [passed,words,mask,decide_eq_true_eq]
  congr 1;apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,List.all_eq_true,List.mem_ofFn]
  constructor
  · intro h y hy;obtain ⟨j,rfl⟩:=hy;exact h j
  · intro h j;exact h _ ⟨j,rfl⟩

def flag (g:Row (d+1)) (i:Fin (2^(d+1))) := passed g (word _ i)
def pick_ (g:Row (d+1)) : Fin (2^(d+1)) := ⟨FilterRank.firstCode (flag g)-1,by
  unfold FilterRank.firstCode
  cases h:(List.finRange (2^(d+1))).find? (flag g) with
  | none=>exact Nat.two_pow_pos _
  | some i=>simpa only [Option.elim_some,Nat.add_sub_cancel] using i.isLt⟩

theorem selected_ (g:Row (d+1)) : word _ (pick_ g)=selectedWord g := by
  have of_:words (d+1)=(List.finRange (2^(d+1))).map (word (d+1)):=by simp [words,List.ofFn_eq_map]
  rw [selectedWord,of_,List.find?_map]
  change word _ (pick_ g)=(((List.finRange (2^(d+1))).find? (flag g)).map (word _)).getD _
  cases h:(List.finRange (2^(d+1))).find? (flag g) with
  | none=>
    have ix:(pick_ g).val=0:=by simp [pick_,FilterRank.firstCode,h]
    unfold word;apply congrArg packed
    rw [WalshTape.Recovered.numbered_big,ix]
    funext i;simp [WalshTape.Coordinates.big,WalshTape.Coordinates.reverse_,RankReduction.Physical.Walsh.character]
  | some j=>
    have ix:pick_ g=j:=by apply Fin.ext;change FilterRank.firstCode (flag g)-1=j.val;simp [FilterRank.firstCode,h]
    rw [ix];rfl

set_option maxHeartbeats 1800000 in
theorem noncube_file {α:Type} (s:α→Word) (d:α→ℕ) (g:(x:α)→Row (d x+1))
    (gg:Computes s (fun x=>RawTape.bits (g x))) (deg:N s (fun x=>d x+1)) (q:N s (fun x=>2^(d x+1))) :
    Computes s (fun x=>RawTape.bits (selectedWord (g x))) := by
  let row:=fun z:Σx,Fin (2^(d x+1))=>Files.pair (s z.1) (tally z.2.val)
  have old:Computes row (s∘Sigma.fst):=(copy row).computes.first
  have dd:=old.then_ (deg.reindex Sigma.fst)
  have vv:=numbered_file row (fun z=>d z.1+1) Sigma.snd dd (copy row).computes.second
  have flags:=passed_file row (fun z=>d z.1) (fun z=>g z.1) (fun z=>word (d z.1+1) z.2) (old.then_ (gg.reindex Sigma.fst)) vv dd (old.then_ (q.reindex Sigma.fst))
  have out:=Characters.physical_bits s _ (fun x=>flag (g x)) (fun _=>Nat.two_pow_pos _) q flags
  have choice:=FilterRank.first_ s _ (fun x=>flag (g x)) (fun _=>Nat.two_pow_pos _) q out
  exact (numbered_file s (fun x=>d x+1) (fun x=>pick_ (g x)) deg (minus choice (const s 1))).congr
    (fun x=>congrArg RawTape.bits (selected_ (g x)))

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.noncube_file

