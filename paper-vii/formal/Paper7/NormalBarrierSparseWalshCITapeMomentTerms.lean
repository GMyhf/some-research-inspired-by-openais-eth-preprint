import Paper7.NormalBarrierSparseWalshCITapeRawJobs
import Paper7.NormalBarrierSparseWalshCITapeSignedShift
import Paper7.NormalBarrierSparseWalshCITapeMapRows
import Paper7.MainUniformLabelUpdate

/-! Unmasked raw coefficients contribute to all bit-test channels.
A coordinate-flipped raw coefficient contributes once with negative
sign. Each ticket carries a fixed-width key and a numerator scaled
so that all observations share the same final power-of-two divisor. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.MomentRows
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation
open MainUniform MainUniform.Numbers TapeSeed RawJobs

def seeds (p:Origin) (t:ℕ):=2^(p.degree t)
def masks (p:Origin):=p.v+1
def R (p:Origin) (t:ℕ):=3*p.v+p.degree t+8
def W (p:Origin) (t:ℕ):=p.B t+1+R p t
def seed {t:ℕ} (r:Raw t):=(r.channel/masks r.p)%seeds r.p t
def mask {t:ℕ} (r:Raw t):=r.channel%masks r.p
def key (p:Origin) (t s f i:ℕ):=Files.pair p.source
  (Files.pair (cell (seeds p t) s) (Files.pair (cell (masks p) f) (SignedGroup.word (p.B t+1) i)))
def keyWidth (p:Origin) (t:ℕ):=2*p.source.length+2*seeds p t+2*masks p+(p.B t+1)+3
theorem key_size (p:Origin) (t s f i:ℕ):(key p t s f i).length=keyWidth p t:=by
  simp only [key,NativeDfsLeaf.Product.pair_size,cell_size,SignedGroup.word,encode_length,keyWidth];omega

def base {t:ℕ} (r:Raw t):ℤ:=(2:ℤ)^r.p.v*r.weight
def original {t:ℕ} (r:Raw t) (f:ℕ):SignedGroup.Entry:=(key r.p t (seed r) f r.index,if f=0 then base r+base r else base r)
def flipped {t:ℕ} (r:Raw t):SignedGroup.Entry:=(key r.p t (seed r) (mask r) r.index,-base r)
def terms {t:ℕ} (r:Raw t):List SignedGroup.Entry:=
  if mask r=0 then List.ofFn (fun i:Fin (masks r.p)=>original r i.val) else [flipped r]
def all_ (p:Origin) (t:ℕ):=(jobs p t).flatMap terms

def wire (w:ℕ) (r:SignedGroup.Entry):=TapeSort.rowBytes (SignedGroup.ticket w r)
def program (t:ℕ):MapRows.Spec (Raw t):=
  ⟨Raw.file,fun r=>Scratch.Map.record (tally (keyWidth r.p t)),
    fun r=>Scratch.Map.records ((terms r).map (wire (W r.p t)))⟩

theorem dims {α:Type} {src:α→Word} {p:α→Origin} (t:ℕ) (tp:0<t) (held:Computes src (Origin.source∘p)):
    N src (fun x=>(p x).B t) ∧ N src (fun x=>seeds (p x) t) ∧ N src (masks∘p) ∧ N src (fun x=>W (p x) t) ∧ N src (fun x=>keyWidth (p x) t) := by
  have n:=ShortFiles.length_ held
  have v:=held.then_ (padded_.reindex p)
  have b:=held.then_ ((B_ t tp).reindex p)
  have q:=held.then_ ((order_ t).reindex p)
  have d:=held.then_ ((degree_ t).reindex p)
  have f:=plus v (const src 1)
  refine ⟨b,q,f,plus (plus b (const src 1)) (plus (plus (mul (const src 3) v) d) (const src 8)),?_⟩
  exact plus (plus (plus (plus (mul (const src 2) n) (mul (const src 2) q)) (mul (const src 2) f)) (plus b (const src 1))) (const src 3)

theorem key_ {α:Type} {src:α→Word} {p:α→Origin} {s f i:α→ℕ} (t:ℕ) (tp:0<t) (held:Computes src (Origin.source∘p))
    (sv:N src s) (fv:N src f) (bin:Words.Out src (fun x=>(p x).B t+1) (fun x=>(i x:ℤ)))
    (fs:∀x,s x≤seeds (p x) t) (ff:∀x,f x≤masks (p x)):Computes src (fun x=>key (p x) t (s x) (f x) (i x)) := by
  obtain ⟨_,q,v,_,_⟩:=dims t tp held
  exact held.both ((Labels.store_cell src _ _ fs q sv).both ((Labels.store_cell src _ _ ff v fv).both bin))

theorem ticket_ {α:Type} {src k:α→Word} {w:α→ℕ} {z:α→ℤ} (key:Computes src k) (v:Words.Out src w z):
    Computes src (fun x=>Scratch.Map.record (wire (w x) (k x,z x))):=TapeGroup.boxed (key.both (key.both v))

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1600000 in
theorem register_(t:ℕ) (tp:0<t):
    let src:=@Raw.file t
    Words.Out src (fun r=>W r.p t) (@base t) := by
  let src:=@Raw.file t;let p:=@Raw.p t
  have all_:Computes src src:=(copy src).computes
  have held:Computes src (Origin.source∘p):=all_.first
  obtain ⟨b,_,_,width,_⟩:=dims t tp held
  have raw:Words.Out src (fun r=>r.p.B t+1) (@Raw.weight t):=by
    apply all_.second.second.second.second.congr;intro r
    change encode _ r.val=encode _ ((r.weight:ℤ):FinitePrecision.Word (r.p.B t+1));rw [Raw.weight,ZMod.coe_valMinAbs]
  have resize:=SignedTape.resize b width raw weight_valid
  have v:=held.then_ (padded_.reindex p)
  exact Words.arithmetic src _ _ _ .mul (SignedTape.power width v) resize

end Paper7.NormalBarrier.SparseWalshCI.MomentRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.MomentRows.register_

