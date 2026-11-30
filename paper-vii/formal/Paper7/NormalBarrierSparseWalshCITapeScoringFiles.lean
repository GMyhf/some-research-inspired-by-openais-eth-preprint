import Paper7.NormalBarrierSparseWalshCITapeScoringMass
import Paper7.NormalBarrierSparseWalshCITapeResidualRows
import Paper7.NormalBarrierSparseWalshCITapeStageIndex

/-! Assemble all trial score transactions on one ordinary tape. Every
original coordinate is copied to all trial tags; every sparse trial
coefficient contributes only at its actual rehashed bins. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.ScoringRows
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation ModelProjection
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

structure Input (t:ℕ) where
  b:VectorRows.Bank t
  xs:List (TrialRows.Key b.p t×ℤ)
def Input.origin {t:ℕ} (i:Input t):=i.b.p
def Input.source {t:ℕ} (i:Input t):=i.origin.source
def Input.raw {t:ℕ} (i:Input t):=i.b.order.map (fun a=>record a (i.b.val a))
def item {p:Origin} {t:ℕ} (e:TrialRows.Key p t×ℤ):Term:=ModelProjection.term (cell (seeds p t) e.1.1.val) (e.1.2,e.2)
def Input.terms {t:ℕ} (i:Input t):=i.xs.map item
def Input.models {t:ℕ} (i:Input t):=i.terms.map (ModelProjection.file t)
def Input.packet {t:ℕ} (i:Input t):=MarkedRows.packet i.raw i.models
def data {p:Origin} (t:ℕ) (rs:List (Coord p t×ℤ)):=ScalarRows.data (R p t) (KeyedSums.entries (code p t) rs)
theorem data_append {p:Origin} (t:ℕ) (x y:List (Coord p t×ℤ)):data t (x++y)=data t x++data t y:=by
  simp only [data,ScalarRows.data,KeyedSums.entries,List.map_append,Scratch.Map.records,List.flatMap_append]
theorem written {p:Origin} (t:ℕ) (e:TrialRows.Key p t×ℤ):
    ModelProjection.all_ t true (item e)=data t ((moves t (e.1.2,e.2)).map (tag e.1.1)) := by
  simp only [ModelProjection.all_,batch,data,moves,ScalarRows.data,KeyedSums.entries,List.map_flatten,List.map_ofFn,
    Scratch.Map.records,List.flatMap_def,List.flatten_flatten,Function.comp_def];rfl
theorem debits {t:ℕ} (i:Input t):i.terms.flatMap (ModelProjection.all_ t true)=data t (jobs t i.xs):=by
  unfold Input.terms jobs
  induction i.xs with
  | nil=>rfl
  | cons e xs ih=>simp only [List.map_cons,List.flatMap_cons,data_append,written,ih]

abbrev Seeded (t:ℕ):=Σr:MomentRows.Input t,Fin (seeds r.p t)
def sample {t:ℕ} (r:MomentRows.Input t):=record r.a r.z
def labelFile {t:ℕ} (d:Seeded t):=Files.pair (sample d.1) (tally d.2.val)
def point {t:ℕ} (d:Seeded t):=Scratch.Map.record (Files.pair (coord (d.2,d.1.a)) (SignedGroup.word (R d.1.p t) d.1.z))
def groundCopy (t:ℕ) (r:MomentRows.Input t):=(List.ofFn (fun j:Fin (seeds r.p t)=>point (⟨r,j⟩:Seeded t))).flatten
def setup (t:ℕ):MapRows.Spec (MomentRows.Input t):=⟨sample,fun _=>[],groundCopy t⟩
theorem copyPoint (t:ℕ):Computes (@labelFile t) point := by
  let s:=@labelFile t;let p:=fun d:Seeded t=>d.1.p
  have orig:Computes s (fun d=>sample d.1):=(Files.copy s).computes.first
  have held:Computes s (Origin.source∘p):=orig.first.first
  have id_:N s (fun d=>d.2.val):=(Files.copy s).computes.second
  have c:=Labels.store_cell s (fun d=>seeds d.1.p t) (fun d=>d.2.val) (fun d=>d.2.isLt.le) (held.then_ ((order_ t).reindex p)) id_
  exact TapeGroup.boxed ((c.both orig.first).both orig.second)
theorem copyLocal (t:ℕ):Computes (@sample t) (groundCopy t) := by
  let s:=@sample t
  have held:Computes s (Origin.source∘(@MomentRows.Input.p t)):=(Files.copy s).computes.first.first
  exact Records.joined_ s (fun r=>seeds r.p t) (fun r j=>point (⟨r,j⟩:Seeded t)) (held.then_ ((order_ t).reindex (@MomentRows.Input.p t))) (copyPoint t)
theorem copiesData {t:ℕ} (r:MomentRows.Input t):groundCopy t r=data t (copy (seeds r.p t) (r.a,r.z)) := by
  simp only [groundCopy,data,copy,ScalarRows.data,KeyedSums.entries,List.map_ofFn,Scratch.Map.records,List.flatMap_def];rfl
theorem groundData {t:ℕ} (i:Input t):MapRows.result (setup t) i.b.rows=data t (ground i.b):=by
  rw [MarkedRows.items _ _ (fun _=>rfl)];unfold VectorRows.Bank.rows ground
  induction i.b.order with
  | nil=>rfl
  | cons a xs ih=>change groundCopy t ⟨i.b.p,a,i.b.val a⟩++_ = data t (copy _ (a,i.b.val a)++_)
                  rw [data_append];exact congrArg₂ List.append (copiesData (⟨i.b.p,a,i.b.val a⟩:MomentRows.Input t)) ih
theorem small (t:ℕ) (tp:0<t):MarkedRows.compact (@Input.source t) Input.raw ∧ MarkedRows.compact (@Input.source t) Input.models := by
  let s:=@Input.source t;let p:=@Input.origin t
  have held:Computes s (Origin.source∘p):=(Files.copy s).computes
  obtain ⟨lst,_⟩:=ResidualRows.short_ t tp
  have old:MarkedRows.compact s (@Input.raw t):=LinearPipeline.compactIndex lst (fun i:Input t=>(⟨i.b,[]⟩:ResidualRows.State t))
  refine ⟨old,MarkedRows.bounded (ResidualRows.termWidth t held (held.then_ ((order_ t).reindex p))) ?_⟩
  intro i r hr;obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hr;obtain ⟨q,_,rfl⟩:=List.mem_map.mp hy
  rw [ResidualRows.term_size];change ResidualRows.termSize _ _ (Numbers.cell _ _).length≤_;rw [cell_size];exact le_rfl
theorem sources (t:ℕ) (tp:0<t):LinearPipeline.Stage (@Input.source t) Input.packet (fun i=>data t (transactions i.b i.xs)) := by
  let s:=@Input.source t;obtain ⟨a,b⟩:=small t tp
  have left:LinearPipeline.Stage s Input.packet (fun i=>data t (ground i.b)):=by
    have h:=MarkedRows.half s (@Input.raw t) (@Input.models t) a b false
    have start:MarkedRows.compact s (fun i=>i.b.rows.map (setup t).row):=by
      have e (i:Input t):i.b.rows.map (setup t).row=i.raw:=by simp only [VectorRows.Bank.rows,Input.raw,List.map_map];rfl
      rw [funext e];exact a
    have z:=MarkedRows.mapped s (setup t) (fun i=>i.b.rows) (constant _ []).computes (copyLocal t) start
    have tail:LinearPipeline.Stage s (fun i=>Scratch.Map.records i.raw) (fun i=>data t (ground i.b)):=
      LinearPipeline.specialize z id (fun _=>rfl) (fun i=>by simp only [MapRows.file,VectorRows.Bank.rows,Input.raw,List.map_map];rfl) groundData
    exact LinearPipeline.trans h tail
  have right:LinearPipeline.Stage s Input.packet (fun i=>data t (jobs t i.xs)):=by
    have h:=MarkedRows.half s (@Input.raw t) (@Input.models t) a b true
    have proj:=ResidualRows.projectStage s t tp true (@Input.terms t) b
    exact LinearPipeline.trans h (LinearPipeline.specialize proj id (fun _=>rfl) (fun _=>rfl) debits)
  exact LinearPipeline.specialize (LinearPipeline.append left right) id (fun _=>rfl) (fun _=>rfl)
    (fun i=>(data_append t (ground i.b) (jobs t i.xs)).symm)

end Paper7.NormalBarrier.SparseWalshCI.ScoringRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.ScoringRows.sources

