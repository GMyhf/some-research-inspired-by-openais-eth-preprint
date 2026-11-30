import Paper7.NormalBarrierSparseWalshCITapeVectorDigits
import Paper7.NormalBarrierSparseWalshCITapeSortStage

/-! A coordinate record generates one vector transaction. The same
ordinary head reads its mask position and physically writes zeroes
in every other slot. Seed and bin stay in the sort key. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.VectorRows
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform MainUniform.Numbers TapeSeed MomentRows

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

abbrev Bin (p:Origin) (t:ℕ):=Fin (seeds p t)×Fin (2^(p.B t))
def bucket {p:Origin} {t:ℕ} (q:Bin p t):=
  Files.pair p.source (Files.pair (cell (seeds p t) q.1.val) (SignedGroup.word (p.B t+1) q.2.val))
def width (p:Origin) (t:ℕ):=2*p.source.length+2*seeds p t+(p.B t+1)+2
def slots (p:Origin) (t:ℕ):=masks p*R p t
def group {p:Origin} {t:ℕ} (a:Loc p t):Bin p t:=(a.1,a.2.2)
def lift_ {p:Origin} {t:ℕ} (q:Bin p t) (f:Fin (masks p)):Loc p t:=(q.1,f,q.2)
theorem size {p:Origin} {t:ℕ} (a:Bin p t):(bucket a).length=width p t:=by
  simp only [bucket,NativeDfsLeaf.Product.pair_size,cell_size,SignedGroup.word,encode_length,width];omega

def datum {t:ℕ} (x:Input t):=record x.a x.z
def contribution {t:ℕ} (x:Input t):SignedGroup.Entry:=(bucket (group x.a),(VectorDigits.piece (R x.p t) x.a.2.1.val x.z:ℤ))
def emit (t:ℕ):MapRows.Spec (Input t):=⟨datum,fun r=>Scratch.Map.record (tally (width r.p t)),
  fun r=>Scratch.Map.record (wire (slots r.p t) (contribution r))⟩

theorem cellRead {α:Type} {s:α→Word} {n w:α→ℕ} (r:Computes s (fun x=>cell (w x) (n x))) (fit:∀x,n x≤w x):N s n := by
  let v:=fun x=>cell (w x) (n x)
  apply (r.then_ (substitute v keep).computes).congr;intro x
  simp only [v,cell,List.flatMap_append,ones,zeros,List.append_nil,Nat.min_eq_left (fit x),tally]

theorem keyFields {α:Type} {s:α→Word} {p:α→Origin} {a:(x:α)→Loc (p x) t}
    (k:Computes s (fun x=>locKey (a x))):
    Computes s (Origin.source∘p) ∧ N s (fun x=>(a x).1.val) ∧ N s (fun x=>(a x).2.1.val) ∧
      Words.Out s (fun x=>(p x).B t+1) (fun x=>((a x).2.2.val:ℤ)) ∧ Computes s (fun x=>bucket (group (a x))) :=
  ⟨k.first,cellRead k.second.first (fun x=>(a x).1.isLt.le),cellRead k.second.second.first (fun x=>(a x).2.1.isLt.le),
    k.second.second.second,k.first.both (k.second.first.both k.second.second.second)⟩

theorem widths {α:Type} {s:α→Word} {p:α→Origin} (t:ℕ) (tp:0<t) (holding:Computes s (Origin.source∘p)):
    N s (fun x=>width (p x) t) ∧ N s (fun x=>slots (p x) t) := by
  obtain ⟨b,q,f,_,_⟩:=dims t tp holding
  exact ⟨plus (plus (plus (mul (const s 2) (ShortFiles.length_ holding)) (mul (const s 2) q)) (plus b (const s 1))) (const s 2),
    mul f (R_ t holding)⟩

theorem short (t:ℕ) (tp:0<t):Computes (@datum t) (emit t).header ∧ Computes (@datum t) (emit t).emit := by
  let src:=@datum t;let p:=@Input.p t
  have all_:Computes src src:=(copy src).computes
  obtain ⟨held,_,m,_,key⟩:=keyFields (p:=p) (a:=@Input.a t) all_.first
  have z:Words.Out src (fun x=>R x.p t) Input.z:=all_.second
  have count:=plus (held.then_ (padded_.reindex p)) (const src 1)
  have w:=R_ t held
  let I:=Σx:Input t,Fin (masks x.p)
  let ctx:=fun i:I=>Files.pair (src i.1) (tally i.2.val)
  have old:Computes ctx (src∘Sigma.fst):=(copy ctx).computes.first
  have index:N ctx (fun i=>i.2.val):=(copy ctx).computes.second
  let v:=fun (x:Input t) (j:Fin (masks x.p))=>if j=x.a.2.1 then x.z else 0
  have lane:Words.Out ctx (fun i=>R i.1.p t) (fun i=>v i.1 i.2):=by
    apply (Loops.choose (equals index (old.then_ (m.reindex Sigma.fst))) (old.then_ (z.reindex Sigma.fst))
      (Taylor.zero_ ctx _ (old.then_ (w.reindex Sigma.fst)))).congr
    intro i;by_cases same:i.2=i.1.a.2.1
    · simp [v,same,p,I]
    · have ne:i.2.val≠i.1.a.2.1.val:=fun h=>same (Fin.ext h);simp [v,ne,same,p,I]
  have write:=Words.write src (fun x=>R x.p t) (fun x=>masks x.p) v (fun _=>Nat.succ_pos _) count lane
  have filled:Words.Out src (fun x=>slots x.p t) (fun x=>(VectorDigits.piece (R x.p t) x.a.2.1.val x.z:ℤ)):=by
    apply write.congr;intro x
    rw [←VectorDigits.as_bank,←VectorDigits.encode_pack];change SignedGroup.word _ _=SignedGroup.word _ _
    dsimp only [v];rw [VectorDigits.one];rfl
  exact ⟨TapeGroup.boxed (widths t tp held).1,ticket_ key filled⟩

end Paper7.NormalBarrier.SparseWalshCI.VectorRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.VectorRows.short

