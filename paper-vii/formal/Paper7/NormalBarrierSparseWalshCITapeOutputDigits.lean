import Paper7.NormalBarrierSparseWalshCITapeRecoveredPairs
import Paper7.NormalBarrierSparseWalshCITapeIteratedModels
import Paper7.AlgebraPermissionExposedParameterField

/-! Ordinary byte conversion from the actual terminal residue word to
the manuscript's sign-and-magnitude integer code and original
frequency bits. This includes odd ambient dimensions and zero width. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.OutputDigits
open QuadraticVerifier QuotientRecovery TapeSeed MomentRows GuessRow RecoveredPairs
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers CircuitLanguages CircuitLanguages.Preparation
open scoped Classical
set_option maxRecDepth 7000
set_option maxHeartbeats 1150000

theorem absNat {z:ℤ} {n:ℕ} (h:|z|≤(2:ℤ)^n):z.natAbs≤2^n:=by
  have v:(z.natAbs:ℤ)≤((2^n:ℕ):ℤ):=by rw [Int.natCast_natAbs];exact_mod_cast h
  exact_mod_cast v
theorem signedCode {I:Type} {s:I→Word} {w:I→ℕ} {z:I→ℤ} (n:N s w)
    (raw:Words.Out s (fun a=>w a+2) z) (fit:∀a,|z a|≤(2:ℤ)^(w a)):Computes s (fun a=>signed (w a) (z a)) := by
  let k:=fun a=>w a+1
  have w1:N s k:=plus n (const s 1)
  have w2:N s (fun a=>k a+1):=plus w1 (const s 1)
  have bound (a:I):(z a).natAbs<2^(k a):=by dsimp only [k];rw [pow_succ];have h:=absNat (fit a);have pos:=Nat.two_pow_pos (w a);omega
  let bits:=fun (a:I) (j:Fin (k a+1))=>((z a:FinitePrecision.Word (k a+1)).val).testBit j.val
  have ds:Computes s (fun a=>List.ofFn (bits a)):=raw.congr (fun _=>NativeBinary.low_digits _ _)
  have neg:Computes s (fun a=>[decide (z a<0)]):=by
    apply (FilterRank.bit_ s (fun a=>k a+1) bits (fun a=>Fin.last (k a)) ds w1).congr
    intro a;exact congrArg List.singleton (PermissionGaussianSignedWord.high _ _ (bound a))
  have mag:=SignedTape.abs_ w1 raw bound
  have low:=BinaryCap.extend (n:=fun a=>(z a).natAbs) w2 w1 mag (fun a=>(bound a).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  let words:=fun a=>SignedGroup.word (k a) ((z a).natAbs:ℤ)
  have rev:=low.then_ (CircuitBlocks.Boundary.Deployment.reverse_file.reindex words).computes
  apply (neg.append rev).congr;intro a
  simp only [signed,Function.comp_apply,words,SignedGroup.word,Int.cast_natCast,encode_cast,List.cons_append,List.nil_append]
  exact congrArg (List.cons (decide (z a<0))) (PermissionExposedParameterField.field_reverse _ _ (bound a)).symm
theorem project_bytes (n:ℕ):∀x:X (prepare n).width,ShiftVector.bytes ((prepare n).project x)=
    (if n=(prepare n).width then ShiftVector.bytes x else (ShiftVector.bytes x).tail) := by
  let P:Padding n→Prop:=fun p=>∀x:X p.width,ShiftVector.bytes (p.project x)=if n=p.width then ShiftVector.bytes x else (ShiftVector.bytes x).tail
  change P (prepare n);unfold prepare;split
  · intro x;rw [if_pos rfl];rfl
  · intro x;rw [if_neg (show n≠n+1 by omega)]
    have h:ShiftVector.bytes x=_::ShiftVector.bytes (x∘Fin.succ):=List.ofFn_succ
    rw [h];rfl
structure Entry where
  p:Origin
  x:X p.v
def term (r:Entry):=ModelProjection.term [] (p:=r.p) (r.x,target r.p.c r.x)
def file (t:ℕ) (r:Entry):=ModelProjection.file t (term r)
def freq (r:Entry):=ShiftVector.bytes (RecoveredPairs.original r.p r.x)
def value (r:Entry):=signed r.p.n (coeff r.p r.x)
def row (r:Entry):=Files.pair (freq r) (value r)
theorem source (t:ℕ):Computes (file t) (Origin.source∘Entry.p):=(Files.copy (file t)).computes.first.first.first
theorem frequency (t:ℕ):Computes (file t) freq := by
  let s:=file t;let held:=source t
  have width:=held.then_ (TapeSeed.width_.reindex Entry.p);have wide:=held.then_ (padded_.reindex Entry.p)
  have bytes:Computes s (fun r=>ShiftVector.bytes r.x):=(Files.copy s).computes.first.second
  apply (Loops.choose (equals width wide) bytes (ShortFiles.tail_ bytes)).congr
  intro r;simp only [decide_eq_true_eq];exact (project_bytes r.p.n r.x).symm
theorem fits (p:Origin) (x:X p.v) (t:ℕ):2*(target p.c x).natAbs<2^(R p t):=by
  have h:=absNat (walsh_bound (extended (predicate p.c)) x)
  change (target p.c x).natAbs≤2^p.v at h
  have big:p.v+1<R p t:=by dsimp only [R];omega
  have po:=Nat.pow_lt_pow_right (a:=2) (by decide) big;rw [pow_succ] at po;omega
theorem raw_ (t:ℕ):Words.Out (file t) (fun r=>R r.p t) (fun r=>target r.p.c r.x):=(Files.copy (file t)).computes.second
theorem newWidth (t:ℕ):N (file t) (fun r=>(r.p.v-r.p.n)+(r.p.n+2)):=by
  let s:=file t;let held:=source t
  have orig:=held.then_ (TapeSeed.width_.reindex Entry.p);have pad:=held.then_ (padded_.reindex Entry.p)
  exact plus (minus pad orig) (plus orig (const s 2))
theorem room (r:Entry) (t:ℕ):0<R r.p t:=by dsimp only [R];omega
attribute [local irreducible] Origin.source Origin.degree target file
theorem widened (t:ℕ):Words.Out (file t) (fun r=>(r.p.v-r.p.n)+(r.p.n+2)) (fun r=>target r.p.c r.x):=
  @SignedLiteral.resize Entry (file t) (fun r=>R r.p t) (fun r=>(r.p.v-r.p.n)+(r.p.n+2)) (fun r=>target r.p.c r.x)
    (fun r=>room r t) (fun r=>fits r.p r.x t) (R_ t (source t)) (newWidth t) (raw_ t)
theorem signed_ (t:ℕ):Computes (file t) value := by
  let s:=file t;let held:=source t
  have orig:=held.then_ (TapeSeed.width_.reindex Entry.p);have pad:=held.then_ (padded_.reindex Entry.p)
  have reduced:=SignedTape.divPow (minus pad orig) (plus orig (const s 2)) (widened t)
  exact signedCode orig reduced (fun r=>bound r.p r.x)
theorem data (t:ℕ):Computes (file t) row:=(frequency t).both (signed_ t)
theorem nonzero_match (t:ℕ):Computes (file t) (fun r=>[decide (target r.p.c r.x=0)]) := by
  let s:=file t
  have raw:Words.Out s (fun r=>R r.p t) (fun r=>target r.p.c r.x):=raw_ t
  have zero:=Taylor.zero_ s _ (R_ t (source t))
  apply (MeasurementVector.equal_ raw zero).congr;intro r;apply congrArg List.singleton;apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq];constructor
  · intro equal;have e:=SignedTape.word_injective _ equal
    have valid:=fits r.p r.x t
    have v:=congrArg (fun w:FinitePrecision.Word (R r.p t)=>NativeHermiteMachine.Coefficients.readSigned (R r.p t) (encode _ w)) e
    change NativeHermiteMachine.Coefficients.readSigned (R r.p t) (SignedGroup.word (R r.p t) (target r.p.c r.x))=NativeHermiteMachine.Coefficients.readSigned (R r.p t) (SignedGroup.word (R r.p t) 0) at v
    exact ((NativeHermiteMachine.Coefficients.read_word _ _ valid).symm.trans v).trans (NativeHermiteMachine.Coefficients.read_word _ 0 (Nat.two_pow_pos _))

  · intro equal;rw [equal]
end Paper7.NormalBarrier.SparseWalshCI.OutputDigits
#print axioms Paper7.NormalBarrier.SparseWalshCI.OutputDigits.frequency
#print axioms Paper7.NormalBarrier.SparseWalshCI.OutputDigits.signed_
#print axioms Paper7.NormalBarrier.SparseWalshCI.OutputDigits.nonzero_match
