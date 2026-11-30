import Paper7.NormalBarrierSparseWalshCITapeProjectionMass
import Paper7.NormalBarrierSparseWalshCITapeMarkedRows

/-! Compact model records and the immutable original bank occupy separate
marked streams. Each frequency is actually rehashed through every seed;
a signed radix aggregation then emits every exact residual coordinate. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.ResidualRows
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation
open MainUniform MainUniform.Numbers ModelProjection
open scoped Classical BigOperators
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

structure State (t:ℕ) where
  b:VectorRows.Bank t
  xs:Entries b.p
def State.origin {t:ℕ} (c:State t):=c.b.p
def State.source {t:ℕ} (c:State t):=c.origin.source
def State.bankRows {t:ℕ} (c:State t):=c.b.order.map (fun a=>record a (c.b.val a))
def State.terms {t:ℕ} (c:State t):=c.xs.map (ModelProjection.term [])
def State.modelRows {t:ℕ} (c:State t):=c.terms.map (ModelProjection.file t)
def State.input {t:ℕ} (c:State t):=MarkedRows.packet c.bankRows c.modelRows
def State.positive {t:ℕ} (c:State t):=c.b.order.map (fun a=>(a,c.b.val a))
def State.negative {t:ℕ} (c:State t):=c.xs.flatMap (moves t)
def State.transactions {t:ℕ} (c:State t):=c.positive++c.negative
def State.keys {t:ℕ} (c:State t):=KeyedSums.keys (locCode c.origin t) c.transactions

theorem visits {t:ℕ} (c:State t) (a:Loc c.origin t):a∈c.keys := by
  apply (KeyedSums.occurs _ _ _).2;rw [State.transactions,List.map_append]
  apply List.mem_append_left;apply List.mem_map.mpr;exact ⟨(a,c.b.val a),List.mem_map_of_mem (c.b.full a),rfl⟩
def State.output {t:ℕ} (c:State t):VectorRows.Bank t:=⟨c.origin,c.keys,fun a=>c.b.val a-census (read c.xs) a,
  KeyedSums.unique ..,visits c⟩
theorem ground {t:ℕ} (c:State t) (a:Loc c.origin t):KeyedSums.sum_ a c.positive=c.b.val a := by
  rw [KeyedSums.sum_,State.positive,List.map_map]
  change (c.b.order.map (fun i=>if i=a then c.b.val i else 0)).sum=_
  rw [←List.sum_toFinset _ c.b.unique,VectorRows.complete]
  refine (Finset.sum_eq_single a (fun i _ ne=>if_neg ne) (fun h=>(h (Finset.mem_univ _)).elim)).trans (if_pos rfl)
theorem sum_ {t:ℕ} (c:State t) (a:Loc c.origin t):KeyedSums.sum_ a c.transactions=c.output.val a := by
  exact (sum_append a c.positive c.negative).trans ((congrArg₂ (·+·) (ground c a)
    (balance (p:=c.origin) t a c.xs)).trans (sub_eq_add_neg ..).symm)
theorem result {t:ℕ} (c:State t):SignedGroup.result (R c.origin t) (keyWidth c.origin t)
    (KeyedSums.entries (locCode c.origin t) c.transactions)=c.output.file := by
  refine (KeyedSums.output (locCode c.origin t) (R c.origin t) c.transactions).trans ?_
  apply congrArg Scratch.Map.records;apply List.map_congr_left;intro a _
  exact congrArg (fun z=>Files.pair (locKey a) (SignedGroup.word (R c.origin t) z)) (sum_ c a)

def proj (t:ℕ) (b:Bool):MapRows.Spec Term:=⟨ModelProjection.file t,fun _=>[],ModelProjection.all_ t b⟩
theorem projectStage {α:Type} (src:α→Word) (t:ℕ) (tp:0<t) (b:Bool) (rs:α→List Term)
    (small:MarkedRows.compact src (fun i=>(rs i).map (ModelProjection.file t))):
    LinearPipeline.Stage src (fun i=>Scratch.Map.records ((rs i).map (ModelProjection.file t)))
      (fun i=>(rs i).flatMap (ModelProjection.all_ t b)) := by
  have h:=MarkedRows.mapped src (proj t b) rs (constant _ []).computes (ModelProjection.local_ t tp b) small
  have eq_ (i:α):MapRows.result (proj t b) (rs i)=(rs i).flatMap (ModelProjection.all_ t b):=MarkedRows.items _ _ (fun _=>rfl)
  rw [funext eq_] at h;exact h

def scalars {p:Origin} (t:ℕ) (xs:List (Loc p t×ℤ)):=ScalarRows.data (R p t) (KeyedSums.entries (locCode p t) xs)
theorem scalars_append {p:Origin} (t:ℕ) (x y:List (Loc p t×ℤ)):scalars t (x++y)=scalars t x++scalars t y := by
  simp only [scalars,ScalarRows.data,KeyedSums.entries,List.map_append,Scratch.Map.records,List.flatMap_append]
theorem negative_one {p:Origin} (t:ℕ) (e:X p.v×ℤ):
    ModelProjection.all_ t false (ModelProjection.term [] e)=scalars t (moves t e) := by
  simp only [ModelProjection.all_,batch,scalars,moves,ScalarRows.data,KeyedSums.entries,List.map_flatten,List.map_ofFn,
    Scratch.Map.records,List.flatMap_def,List.flatten_flatten,Function.comp_def]
  rfl
theorem negative_file {t:ℕ} (c:State t):c.terms.flatMap (ModelProjection.all_ t false)=scalars t c.negative := by
  unfold State.terms State.negative
  induction c.xs with
  | nil=>rfl
  | cons r l ih=>simp only [List.map_cons,List.flatMap_cons,scalars_append,negative_one,ih]

def valueSize (p:Origin) (t:ℕ):=2*keyWidth p t+R p t+1
def termSize (p:Origin) (t:ℕ) (n:ℕ):=2*(2*(2*p.source.length+n+1)+p.v+1)+R p t+1
theorem term_size (t:ℕ) (r:Term):(ModelProjection.file t r).length=termSize r.p t r.tag.length := by
  simp only [ModelProjection.file,ModelProjection.k,termSize,NativeDfsLeaf.Product.pair_size,ShiftVector.size,SignedGroup.word,encode_length]
theorem termWidth {α:Type} {s:α→Word} {p:α→Origin} {n:α→ℕ} (t:ℕ) (held:Computes s (Origin.source∘p)) (tag:N s n):
    N s (fun a=>termSize (p a) t (n a)) := by
  let x:=const s 1;let d:=const s 2
  have length_:=ShortFiles.length_ held;have v:=held.then_ (padded_.reindex p)
  exact plus (plus (mul d (plus (plus (mul d (plus (plus (mul d length_) tag) x)) v) x)) (R_ t held)) x
theorem short_ (t:ℕ) (tp:0<t):MarkedRows.compact (@State.source t) State.bankRows ∧ MarkedRows.compact (@State.source t) State.modelRows := by
  let s:=@State.source t;let p:=@State.origin t
  have held:Computes s (Origin.source∘p):=(copy s).computes
  obtain ⟨_,_,_,_,kw⟩:=dims t tp held
  have value:N s (fun c=>valueSize c.origin t):=plus (plus (mul (const s 2) kw) (R_ t held)) (const s 1)
  constructor
  · apply MarkedRows.bounded value;intro c r hr
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hr
    simp only [record,locKey,addr,NativeDfsLeaf.Product.pair_size,key_size,SignedGroup.word,encode_length];exact le_rfl
  · apply MarkedRows.bounded (termWidth t held (const s 0));intro c r hr
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hr;obtain ⟨e,_,rfl⟩:=List.mem_map.mp ha;exact (term_size t _).le
theorem combined (t:ℕ) (tp:0<t):LinearPipeline.Stage (@State.source t) State.input (fun c=>scalars t c.transactions) := by
  let s:=@State.source t
  obtain ⟨a,b⟩:=short_ t tp
  have left:LinearPipeline.Stage s State.input (fun c=>scalars t c.positive):=by
    have h:=MarkedRows.half s (@State.bankRows t) (@State.modelRows t) a b false
    have fix (c:State t):Scratch.Map.records c.bankRows=scalars t c.positive:=by
      simp only [State.bankRows,scalars,ScalarRows.data,KeyedSums.entries,State.positive,List.map_map];rfl
    change LinearPipeline.Stage s State.input (fun c=>Scratch.Map.records c.bankRows) at h
    rw [funext fix] at h;exact h
  have right:LinearPipeline.Stage s State.input (fun c=>scalars t c.negative):=by
    have h:=MarkedRows.half s (@State.bankRows t) (@State.modelRows t) a b true
    have q:=LinearPipeline.trans h (projectStage s t tp false (@State.terms t) b)
    rw [funext (@negative_file t)] at q;exact q
  have sum:=LinearPipeline.append left right
  rw [show (fun c:State t=>scalars t c.positive++scalars t c.negative)=(fun c=>scalars t c.transactions) from
    funext (fun c=>(scalars_append t c.positive c.negative).symm)] at sum;exact sum

theorem reduced (t:ℕ) (tp:0<t):LinearPipeline.Stage (@State.source t) (fun c=>scalars t c.transactions) (fun c=>c.output.file) := by
  let s:=@State.source t;let p:=@State.origin t
  have held:Computes s (Origin.source∘p):=(copy s).computes
  obtain ⟨_,_,_,_,kw⟩:=dims t tp held
  let rs:=fun c:State t=>KeyedSums.entries (locCode c.origin t) c.transactions
  have exists_ (c:State t):rs c≠[]:=by
    intro e;have h:=List.map_eq_nil_iff.mp e
    have z:Loc c.origin t:=(⟨0,Nat.two_pow_pos _⟩,clear c.origin,⟨0,Nat.two_pow_pos _⟩)
    have m:(z,c.b.val z)∈c.transactions:=List.mem_append_left _ (List.mem_map_of_mem (c.b.full z))
    rw [h] at m;exact List.not_mem_nil m
  have fit (c:State t) (r:SignedGroup.Entry) (hr:r∈rs c):r.1.length=keyWidth c.origin t:=by
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp hr;exact (locCode c.origin t).size v.1
  have h:=ScalarRows.stage s (fun c=>R c.origin t) (fun c=>keyWidth c.origin t) rs (R_ t held) kw exists_ fit
  rw [funext (@result t)] at h;exact h
theorem stage (t:ℕ) (tp:0<t):LinearPipeline.Stage (@State.source t) State.input (fun c=>c.output.file):=
  LinearPipeline.trans (combined t tp) (reduced t tp)

end Paper7.NormalBarrier.SparseWalshCI.ResidualRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.ResidualRows.stage

