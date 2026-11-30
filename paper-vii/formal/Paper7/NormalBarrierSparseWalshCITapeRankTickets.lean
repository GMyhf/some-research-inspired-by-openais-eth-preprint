import Paper7.NormalBarrierSparseWalshCITapeGuessVector
import Paper7.NormalBarrierSparseWalshCITapeRankNumbers
import Paper7.NormalBarrierSparseWalshCITapeQuotaSelection

/-! Each residual bin prints a sortable binary ticket, the numerical
2k threshold, its guessed frequency, and the checked signed gain. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.RankRow
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation
open QuadraticVerifier QuotientRecovery MainUniform MainUniform.Numbers TapeSeed MomentRows VectorRows GuessRow

def maxMag (p:Origin) (t:ℕ):=2^(R p t)-1
def reverseMag {t:ℕ} (x:Job t):=maxMag x.p t-(whole x).natAbs
def span (p:Origin) (t:ℕ):=(p.B t+1)+(R p t+p.degree t)
def sortkey {t:ℕ} (x:Job t):=BitStream.low (x.p.B t+1) x.q.2.val []++
  (BitStream.low (R x.p t) (reverseMag x) []++BitStream.low (x.p.degree t) x.q.1.val [])
def label (p:Origin) (t:ℕ) (s:Fin (seeds p t)):=Files.pair p.source (cell (seeds p t) s.val)
def modelKey (p:Origin) (t:ℕ) (s:Fin (seeds p t)) (x:X p.v):=Files.pair (label p t s) (ShiftVector.bytes x)
def payload {t:ℕ} (x:Job t):=Files.pair (modelKey x.p t x.q.1 (guess_ x)) (SignedGroup.word (R x.p t) (gain x))
def keptRow {t:ℕ} (x:Job t):Quota.Row:=⟨label x.p t x.q.1,BinaryCap.W x.p t,⟨2*x.p.k,BinaryCap.small x.p t⟩,payload x⟩
def setup (t:ℕ):MapRows.Spec (Job t):=⟨GuessRow.file,fun x=>Scratch.Map.record (tally (span x.p t)),
  fun x=>Scratch.Map.record (TapeSort.rowBytes (sortkey x,Quota.file (keptRow x)))⟩

theorem key_length {t:ℕ} (x:Job t):(sortkey x).length=span x.p t:=by
  simp only [sortkey,List.length_append,BitStream.low_length,List.length_nil,Nat.add_zero,span]
theorem mag_fits {t:ℕ} (x:Job t):(whole x).natAbs≤maxMag x.p t:=by
  have old: (whole x).natAbs<2^(K x.p t):=x.fit (clear x.p)
  have mul_:2^(K x.p t)≤2^(R x.p t):=Nat.pow_le_pow_right (by decide) (by dsimp [K,R];omega)
  dsimp only [maxMag];omega
theorem residue (w n:ℕ) (bound:n<2^w):
    ((2^w-1-n:ℕ):FinitePrecision.Word w)=-1-(n:FinitePrecision.Word w) := by
  have eq_:2^w-1-n+1+n=2^w:=by omega
  have h:=congrArg (fun a:ℕ=>(a:FinitePrecision.Word w)) eq_
  simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_self] at h;linear_combination h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1300000 in
theorem reversed (t:ℕ) (raw:Words.Out (@GuessRow.file t) (fun x=>R x.p t) (fun x=>((whole x).natAbs:ℤ))):
    Computes (@GuessRow.file t) (fun x=>BitStream.low (R x.p t) (reverseMag x) []) := by
  let s:=@GuessRow.file t
  have w:=R_ t (GuessRow.params t).1
  have neg:Words.Out s (fun x=>R x.p t) (fun _=>-1):=SignedLiteral.negOne (fun _=>Nat.succ_pos _) w
  apply (Words.arithmetic s _ _ _ .sub neg raw).congr;intro x
  have room:(whole x).natAbs<2^(R x.p t):=by have z:=mag_fits x;have pow_:=Nat.two_pow_pos (R x.p t);dsimp [maxMag] at z;omega
  rw [←encode_cast];apply congrArg (encode _)
  simp only [Words.operation,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_natCast,reverseMag,maxMag,residue _ _ room]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem short (t:ℕ) (tp:0<t):Computes (@GuessRow.file t) (setup t).header ∧ Computes (@GuessRow.file t) (setup t).emit := by
  let s:=@GuessRow.file t;let p:=@Job.p t
  obtain ⟨origin,seed,bin⟩:=GuessRow.params t
  have held:Computes s (Origin.source∘p):=origin
  obtain ⟨_,freq,abs_⟩:=GuessRow.parts t
  have d:=held.then_ ((degree_ t).reindex p)
  have b:=held.then_ ((B_ t tp).reindex p)
  have tape:Computes s (fun x=>BitStream.low (x.p.B t+1) x.q.2.val []):=bin.congr (fun x=>by simp only [Int.cast_natCast,encode_cast])
  have sid:=little_ s (fun x=>x.p.degree t) (fun x=>x.q.1.val) (fun x=>x.q.1.isLt) d seed
  have rank:Computes s sortkey:=tape.append ((reversed t abs_).append sid)
  have c:Computes s (fun x=>cell (seeds x.p t) x.q.1.val):=(copy s).computes.first.second.first
  have key:=origin.both c
  have quota:=held.then_ ((BinaryCap.twice t tp).reindex p)
  have quotaW:=held.then_ ((BinaryCap.capacity t tp).reindex p)
  have value:=GuessRow.checked t tp
  have body:Computes s (fun x=>payload x):=(key.both freq).both value
  have packet:Computes s (fun x=>Quota.file (keptRow x)):=key.both (quotaW.both (quota.both body))
  exact ⟨TapeGroup.boxed (plus (plus b (const s 1)) (plus (R_ t held) d)),TapeGroup.boxed (rank.both packet)⟩

end Paper7.NormalBarrier.SparseWalshCI.RankRow
#print axioms Paper7.NormalBarrier.SparseWalshCI.RankRow.short

