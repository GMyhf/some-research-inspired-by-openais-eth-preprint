import Paper7.NormalBarrierSparseWalshCITapeVectorBank
import Paper7.NormalBarrierSparseWalshCITapeSignedMagnitude
import Paper7.NormalBarrierSparseWalshCITapeHashForward

/-! Read the unmasked and coordinate-selected bins from one real
short vector, recover each frequency bit, hash that frequency on its
own seed and suppress a proposal that fails the bin check. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.GuessRow
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation
open QuadraticVerifier QuotientRecovery MainUniform MainUniform.Numbers TapeSeed MomentRows VectorRows
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def K (p:Origin) (t:ℕ):=3*p.v+p.degree t+7
structure Job (t:ℕ) where
  p:Origin
  q:Bin p t
  v:Fin (masks p)→ℤ
  fit:∀f,(v f).natAbs<2^(K p t)
def file {t:ℕ} (r:Job t):=vectorRow r.q r.v
def whole {t:ℕ} (r:Job t):=r.v (clear r.p)
def guess_ {t:ℕ} (r:Job t):=Decoding.search (whole r) (fun i:Fin r.p.v=>r.v i.succ)
def query {t:ℕ} (r:Job t):HashGrid.Query t:=⟨⟨r.p,r.q.1⟩,guess_ r⟩
def gain {t:ℕ} (r:Job t):=if HashGrid.bin (query r)=r.q.2 then whole r else 0

theorem params (t:ℕ):Computes (@file t) (fun r=>r.p.source) ∧ N (@file t) (fun r=>r.q.1.val) ∧
    Words.Out (@file t) (fun r=>r.p.B t+1) (fun r=>(r.q.2.val:ℤ)) := by
  have k:Computes (@file t) (fun r=>VectorRows.bucket r.q):=(copy _).computes.first
  exact ⟨k.first,cellRead k.second.first (fun r=>r.q.1.isLt.le),k.second.second⟩
theorem small {α:Type} {s:α→Word} {p:α→Origin} (t:ℕ) (holding:Computes s (Origin.source∘p)):N s (fun x=>K (p x) t):=
  plus (plus (mul (const s 3) (holding.then_ (padded_.reindex p))) (holding.then_ ((degree_ t).reindex p))) (const s 7)

theorem parts (t:ℕ):Words.Out (@file t) (fun r=>R r.p t) whole ∧
    Computes (@file t) (fun r=>ShiftVector.bytes (guess_ r)) ∧ Words.Out (@file t) (fun r=>R r.p t) (fun r=>((whole r).natAbs:ℤ)) := by
  let s:=@file t;let p:=@Job.p t
  have origin:Computes s (Origin.source∘p):=(params t).1
  have w:=R_ t origin
  have v:=origin.then_ (padded_.reindex p)
  have vect:Computes s (fun r=>Words.bank (R r.p t) (masks r.p) (Words.expansion r.v)):=
    (show Computes s (fun r=>VectorDigits.data_ (R r.p t) r.v) from (copy s).computes.second).congr (fun r=>VectorDigits.as_bank ..)
  have full:Words.Out s (fun r=>R r.p t) whole:=Words.read s _ _ Job.v (fun r=>clear r.p) w (const s 0) vect
  let I:=Σr:Job t,Fin r.p.v
  let ctx:=fun z:I=>Files.pair (s z.1) (tally z.2.val)
  have old:Computes ctx (s∘Sigma.fst):=(copy ctx).computes.first
  have i:N ctx (fun z=>z.2.val):=(copy ctx).computes.second
  let sel:=fun z:I=>z.1.v z.2.succ
  have selected:Words.Out ctx (fun z=>R z.1.p t) sel:=Words.read ctx _ _ (fun z=>z.1.v) (fun z=>z.2.succ)
    (old.then_ (w.reindex Sigma.fst)) (plus i (const ctx 1)) (old.then_ (vect.reindex Sigma.fst))
  have bit_:=SignedTape.threshold (old.then_ ((small t origin).reindex Sigma.fst)) (old.then_ (full.reindex Sigma.fst)) selected
    (fun z=>z.1.fit (clear z.1.p)) (fun z=>z.1.fit z.2.succ)
  have bits:Computes s (fun r=>ShiftVector.bytes (guess_ r)):=by
    apply (collect_bits s (fun r=>r.p.v) (fun r j=>decide (|whole r|≤2*|r.v j.succ|)) v bit_).congr
    intro r;apply congrArg List.ofFn;funext j;by_cases h:|whole r|≤2*|r.v j.succ| <;>simp [guess_,Decoding.search,h,RankReduction.Tape.bit]
  exact ⟨full,bits,SignedTape.abs_ (small t origin) full (fun r=>r.fit (clear r.p))⟩

theorem checked (t:ℕ) (tp:0<t):Words.Out (@file t) (fun r=>R r.p t) gain := by
  let s:=@file t
  obtain ⟨source,seed,bin⟩:=params t;obtain ⟨v,word,_⟩:=parts t
  have arg:Computes s (HashGrid.file∘query):=(source.both seed).both word
  have hash:=arg.then_ ((HashGrid.binary t tp).reindex query)
  have test:Computes s (fun r=>[decide (HashGrid.bin (query r)=r.q.2)]):=by
    apply (MeasurementVector.equal_ hash bin).congr
    intro r;apply congrArg List.singleton;apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq];constructor
    · intro h
      have wide (j:Fin (2^(r.p.B t))):j.val<2^(r.p.B t+1):=j.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      have same:=MeasurementVector.bitword_injective (w:=r.p.B t+1) ⟨_,wide (HashGrid.bin (query r))⟩ ⟨_,wide r.q.2⟩ (by simpa only [Int.cast_natCast] using h)
      exact Fin.ext (congrArg (@Fin.val (2^(r.p.B t+1))) same)
    · intro eq_;change SignedGroup.word (r.p.B t+1) (HashGrid.bin (query r)).val=SignedGroup.word _ r.q.2.val;rw [eq_]
  apply (Loops.choose test v (Taylor.zero_ s _ (R_ t source))).congr;intro r
  by_cases h:HashGrid.bin (query r)=r.q.2 <;>simp [gain,h]

end Paper7.NormalBarrier.SparseWalshCI.GuessRow
#print axioms Paper7.NormalBarrier.SparseWalshCI.GuessRow.checked

