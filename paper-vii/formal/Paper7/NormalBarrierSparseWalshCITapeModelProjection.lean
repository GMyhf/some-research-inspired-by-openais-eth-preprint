import Paper7.NormalBarrierSparseWalshCITapeFirstProposals
import Paper7.NormalBarrierSparseWalshCITapeScalarRows

/-! A stored sparse coefficient reads its original circuit, signed value
and frequency from the row. For every actual seed it computes a new GUV
bin and prints the corresponding unmasked and coordinate-selected debits. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.ModelProjection
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape TapeSeed MomentRows
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation
open MainUniform MainUniform.Numbers
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

structure Term where
  p:Origin
  tag:Word
  x:X p.v
  z:ℤ
def k (r:Term):=Files.pair (Files.pair r.p.source r.tag) (ShiftVector.bytes r.x)
def file (t:ℕ) (r:Term):=Files.pair (k r) (SignedGroup.word (R r.p t) r.z)
abbrev Spot (t:ℕ):=Σr:Term,Fin (seeds r.p t)
def context {t:ℕ} (d:Spot t):=Files.pair (file t d.1) (tally d.2.val)
def query {t:ℕ} (d:Spot t):HashGrid.Query t:=⟨⟨d.1.p,d.2⟩,d.1.x⟩
def loc {t:ℕ} (d:Spot t) (f:Fin (masks d.1.p)):Loc d.1.p t:=(d.2,f,HashGrid.bin (query d))
def debit (r:Term):Fin (masks r.p)→ℤ:=Fin.cases (-r.z) (fun i=>if r.x i=0 then 0 else -r.z)
def decorated (tagged:Bool) (tag key:Word):=if tagged then Files.pair tag key else key
def line {t:ℕ} (tagged:Bool) (d:Spot t) (f:Fin (masks d.1.p)):=Scratch.Map.record
  (Files.pair (decorated tagged d.1.tag (locKey (loc d f))) (SignedGroup.word (R d.1.p t) (debit d.1 f)))
def batch {t:ℕ} (tagged:Bool) (d:Spot t):=(List.ofFn (line tagged d)).flatten
def all_ (t:ℕ) (tagged:Bool) (r:Term):=(List.ofFn (fun s:Fin (seeds r.p t)=>batch tagged ⟨r,s⟩)).flatten

theorem keyOut {α:Type} {src tag key:α→Word} (b:Bool) (T:Computes src tag) (K:Computes src key):
    Computes src (fun a=>decorated b (tag a) (key a)):=by cases b;exact K;exact T.both K
theorem minus {α:Type} {src:α→Word} {w:α→ℕ} {z:α→ℤ} (width:N src w) (v:Words.Out src w z):
    Words.Out src w (fun a=> -z a) := by
  apply (Words.arithmetic src _ _ _ .sub (Taylor.zero_ src _ width) v).congr
  intro a;simp [Words.operation]
theorem hash_ (t:ℕ) (tp:0<t):Words.Out (@context t) (fun d=>d.1.p.B t+1) (fun d=>((HashGrid.bin (query d)).val:ℤ)) := by
  let s:=@context t
  have inp:Computes s s:=(copy s).computes
  have reg:Computes s (HashGrid.file∘(@query t)):=(inp.first.first.first.first.both inp.second).both inp.first.first.second
  exact reg.then_ ((HashGrid.binary t tp).reindex (@query t))
theorem single {α:Type} {src:α→Word} {d:α→Spot t} {f:(a:α)→Fin (masks (d a).1.p)}
    (tp:0<t) (tagged:Bool) (ctx:Computes src (context∘d)) (ix:N src (fun a=>(f a).val))
    (value:Words.Out src (fun a=>R (d a).1.p t) (fun a=>debit (d a).1 (f a))):
    Computes src (fun a=>line tagged (d a) (f a)) := by
  let p:=fun a=>(d a).1.p
  have held:Computes src (Origin.source∘p):=ctx.first.first.first.first
  have tag:Computes src (fun a=>(d a).1.tag):=ctx.first.first.first.second
  have sid:N src (fun a=>(d a).2.val):=ctx.second
  have h:=ctx.then_ ((hash_ t tp).reindex d)
  have key:=key_ t tp held sid ix h (fun a=>(d a).2.isLt.le) (fun a=>(f a).isLt.le)
  exact TapeGroup.boxed ((keyOut tagged tag key).both value)
theorem switched (w:ℕ) (z:ℤ) (c:F):
    (if RankReduction.Tape.bit c then SignedGroup.word w (-z) else SignedGroup.word w 0)=SignedGroup.word w (if c=0 then 0 else -z) := by
  rcases field_zero_or_one c with rfl|rfl <;>simp [RankReduction.Tape.bit]
theorem chooseDebit {α:Type} {s:α→Word} {w:α→ℕ} {z:α→ℤ} {c:α→F} (ww:N s w) (zz:Words.Out s w z)
    (bit:Computes s (fun a=>[RankReduction.Tape.bit (c a)])):
    Words.Out s w (fun a=>if c a=0 then 0 else -z a) := by
  apply (Loops.choose bit (minus ww zz) (Taylor.zero_ s _ ww)).congr
  intro a;exact switched (w a) (z a) (c a)
theorem debit_succ (r:Term) (i:Fin r.p.v):debit r i.succ=(if r.x i=0 then 0 else -r.z):=by
  simp only [debit,Fin.cases_succ]
abbrev Lane (t:ℕ):=Σd:Spot t,Fin d.1.p.v
def laneCtx {t:ℕ} (a:Lane t):=Files.pair (context a.1) (tally a.2.val)
def lp {t:ℕ} (a:Lane t):=a.1.1.p
def coord {t:ℕ} (a:Lane t):F:=a.1.1.x a.2
theorem laneSource (t:ℕ):Computes (@laneCtx t) (fun a=>context a.1):=(copy (@laneCtx t)).computes.first
theorem laneIndex (t:ℕ):N (@laneCtx t) (fun a=>a.2.val):=(copy (@laneCtx t)).computes.second
theorem laneOrigin (t:ℕ):Computes (@laneCtx t) (Origin.source∘(@lp t)):=(laneSource t).first.first.first.first
theorem laneWord (t:ℕ):Words.Out (@laneCtx t) (fun a=>R (lp a) t) (fun a=>a.1.1.z):=(laneSource t).first.second
theorem laneFreq (t:ℕ):Computes (@laneCtx t) (fun a=>ShiftVector.bytes a.1.1.x):=(laneSource t).first.first.second
theorem laneBit (t:ℕ):Computes (@laneCtx t) (fun a=>[RankReduction.Tape.bit (coord a)]):=
  FilterRank.bit_ (@laneCtx t) (fun a=>(lp a).v) (fun a j=>RankReduction.Tape.bit (a.1.1.x j)) (fun a=>a.2) (laneFreq t) (laneIndex t)
theorem laneValue (t:ℕ):Words.Out (@laneCtx t) (fun a=>R (lp a) t) (fun a=>debit a.1.1 a.2.succ) := by
  have v:=chooseDebit (R_ t (laneOrigin t)) (laneWord t) (laneBit t)
  exact v.congr (fun a=>congrArg (SignedGroup.word (R (lp a) t)) (debit_succ a.1.1 a.2).symm)
theorem masked (t:ℕ) (tp:0<t) (b:Bool):
    Computes (@laneCtx t) (fun a=>line b a.1 a.2.succ):=
  single (d:=fun a:Lane t=>a.1) (f:=fun a=>a.2.succ) tp b (laneSource t)
    (plus (laneIndex t) (const (@laneCtx t) 1)) (laneValue t)
theorem perSeed (t:ℕ) (tp:0<t) (b:Bool):Computes (@context t) (batch b) := by
  let s:=@context t;let p:=fun d:Spot t=>d.1.p
  have old:Computes s s:=(copy s).computes
  have held:Computes s (Origin.source∘p):=old.first.first.first.first
  have z:Words.Out s (fun d=>R d.1.p t) (fun d=>d.1.z):=old.first.second
  have first:Computes s (fun d=>line b d (clear d.1.p)):=single (d:=id) (f:=fun d:Spot t=>clear d.1.p) tp b old (const s 0) (minus (R_ t held) z)
  have tail:=Records.joined_ s (fun d=>d.1.p.v) (fun d j=>line b d j.succ) (held.then_ (padded_.reindex p)) (masked t tp b)
  apply (first.append tail).congr;intro d;rw [batch,List.ofFn_succ,List.flatten_cons];rfl

theorem local_ (t:ℕ) (tp:0<t) (b:Bool):Computes (file t) (all_ t b) := by
  have held:Computes (file t) (Origin.source∘Term.p):=(copy (file t)).computes.first.first.first
  exact Records.joined_ (file t) (fun r=>seeds r.p t) (fun r i=>batch b ⟨r,i⟩)
    (held.then_ ((order_ t).reindex Term.p)) (perSeed t tp b)

end Paper7.NormalBarrier.SparseWalshCI.ModelProjection
#print axioms Paper7.NormalBarrier.SparseWalshCI.ModelProjection.local_

