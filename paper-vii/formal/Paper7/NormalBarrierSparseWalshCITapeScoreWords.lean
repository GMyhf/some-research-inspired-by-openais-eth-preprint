import Paper7.NormalBarrierSparseWalshCITapeTrialResiduals

/-! Physical absolute-value registers and a second signed radix reduction
sum only the true unmasked coordinates of each trial. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.ScoreWords
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows GuessRow RankRow
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation ScoringRows SparseRounds
open scoped Classical BigOperators
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

def seedCode (p:Origin) (t:ℕ):KeyedSums.Code (Fin (seeds p t)):=⟨label p t,tagSize p t,label_size p,by
  intro i j h;exact cell_injective _ _ _ (PermissionBridgeOrdinary.pair_injective h).2⟩
structure Row (t:ℕ) where
  p:Origin
  a:Coord p t
  z:ℤ
  fit:z.natAbs<2^(K p t)
def Row.file {t:ℕ} (r:Row t):=Files.pair (coord r.a) (SignedGroup.word (R r.p t) r.z)
def weight {p:Origin} {t:ℕ} (a:Coord p t) (z:ℤ):ℤ:=if a.2.2.1.val=0 then (z.natAbs:ℤ) else 0
def spec (t:ℕ):MapRows.Spec (Row t):=⟨Row.file,fun _=>[],fun r=>Scratch.Map.record
  (Files.pair (label r.p t r.a.1) (SignedGroup.word (R r.p t) (weight r.a r.z)))⟩
theorem switched (w j:ℕ) (z:ℤ):(if decide (j=0) then SignedGroup.word w z else SignedGroup.word w 0)=
    SignedGroup.word w (if j=0 then z else 0):=by by_cases h:j=0 <;>simp only [h,decide_true,decide_false,if_true,if_false,Bool.false_eq_true]
theorem lane {α:Type} {s:α→Word} {k ix:α→ℕ} {z:α→ℤ} (kk:N s k) (index:N s ix)
    (reg:Words.Out s (fun a=>k a+1) z) (fits:∀a,(z a).natAbs<2^k a):
    Words.Out s (fun a=>k a+1) (fun a=>if ix a=0 then ((z a).natAbs:ℤ) else 0) := by
  have mag:=SignedTape.abs_ kk reg fits
  apply (Loops.choose (equals index (const s 0)) mag (Taylor.zero_ s _ (plus kk (const s 1)))).congr
  intro a;exact switched (k a+1) (ix a) ((z a).natAbs:ℤ)
theorem local_ (t:ℕ):Computes (@Row.file t) (spec t).emit := by
  let s:=@Row.file t;let p:=@Row.p t
  have f:Computes s s:=(Files.copy s).computes
  have loc:Computes s (fun r=>locKey r.a.2):=f.first.second
  obtain ⟨orig,_,mask,_,_⟩:=VectorRows.keyFields (p:=p) (a:=fun r=>r.a.2) loc
  have tag:Computes s (fun r=>label r.p t r.a.1):=orig.both f.first.first
  have value:Words.Out s (fun r=>R r.p t) Row.z:=f.second
  have out:Words.Out s (fun r=>R r.p t) (fun r=>weight r.a r.z):=lane (GuessRow.small t orig) mask value (fun r=>r.fit)
  exact TapeGroup.boxed (tag.both out)
def rows (m:Model) (t:ℕ):List (Row t):=(evaluating m t).keys.map (fun a=>⟨m.p,a,(evaluating m t).err a,trial_fit m t a⟩)
def weights (m:Model) (t:ℕ):List (Fin (seeds m.p t)×ℤ):=(evaluating m t).keys.map (fun a=>(a.1,weight a ((evaluating m t).err a)))
def data (p:Origin) (t:ℕ) (xs:List (Fin (seeds p t)×ℤ)):=ScalarRows.data (R p t) (KeyedSums.entries (seedCode p t) xs)
def amount (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):=KeyedSums.sum_ s (weights m t)
def keys (m:Model) (t:ℕ):=KeyedSums.keys (seedCode m.p t) (weights m t)
def scores (m:Model) (t:ℕ):=Scratch.Map.records ((keys m t).map (fun s=>Files.pair (label m.p t s) (SignedGroup.word (R m.p t) (amount m t s))))
theorem source_eq (m:Model) (t:ℕ):MapRows.file (spec t) (rows m t)=(evaluating m t).residuals:=by
  simp only [MapRows.file,rows,ScoringRows.Input.residuals,ScoringRows.Input.rows,List.map_map];rfl
theorem sent (m:Model) (t:ℕ):MapRows.result (spec t) (rows m t)=data m.p t (weights m t):=by
  rw [MarkedRows.items _ _ (fun _=>rfl)]
  simp only [rows,weights,data,ScalarRows.data,KeyedSums.entries,List.flatMap_map,List.map_map,Scratch.Map.records];rfl
theorem transactions (t:ℕ) (tp:0<t):LinearPipeline.Stage Model.source (fun m=>(evaluating m t).residuals) (fun m=>data m.p t (weights m t)) := by
  let s:=Model.source
  have root:Computes s (Origin.source∘Model.p):=(Files.copy s).computes
  let bound:=fun m:Model=>2*ScoringRows.width m.p t+R m.p t+1
  have small:N s bound:=plus (plus (mul (const s 2) (ScoringRows.width_ t tp root)) (R_ t root)) (const s 1)
  have fit (m:Model) (r:Row t) (hr:r∈rows m t):((spec t).row r).length≤bound m:=by
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hr
    change (Files.pair (coord a) (SignedGroup.word (R m.p t) _)).length≤_
    rw [NativeDfsLeaf.Product.pair_size,show (coord a).length=ScoringRows.width m.p t from (ScoringRows.code m.p t).size a,show (SignedGroup.word _ _).length=R m.p t from encode_length ..]
  exact LinearPipeline.specialize (LinearPipeline.mapStage s (spec t) (fun m=>rows m t) bound (constant _ []).computes
    (local_ t) small fit) id (fun _=>rfl) (fun m=>source_eq m t) (fun m=>sent m t)
theorem occurs (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):s∈(weights m t).map Prod.fst := by
  let i:=evaluating m t
  let a:Coord m.p t:=(s,s,clear m.p,⟨0,Nat.two_pow_pos _⟩)
  have h:=ScoringRows.full i.b i.xs a
  rw [weights,List.map_map];exact List.mem_map.mpr ⟨a,h,rfl⟩
theorem totals (t:ℕ):LinearPipeline.Stage Model.source (fun m=>data m.p t (weights m t)) (fun m=>scores m t) := by
  let s:=Model.source
  have root:Computes s (Origin.source∘Model.p):=(Files.copy s).computes
  have w:N s (fun m=>tagSize m.p t):=plus (plus (mul (const s 2) (ShortFiles.length_ root)) (root.then_ ((order_ t).reindex Model.p))) (const s 1)
  let rs:=fun m:Model=>KeyedSums.entries (seedCode m.p t) (weights m t)
  have pos (m:Model):rs m≠[]:=by
    intro e;have gone:=List.map_eq_nil_iff.mp e
    have h:=occurs m t ⟨0,Nat.two_pow_pos _⟩;rw [gone] at h;exact List.not_mem_nil h
  have fit (m:Model) (r:SignedGroup.Entry) (hr:r∈rs m):r.1.length=tagSize m.p t:=by
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hr;exact label_size .. 
  have run:=ScalarRows.stage s (fun m=>R m.p t) (fun m=>tagSize m.p t) rs (R_ t root) w pos fit
  exact LinearPipeline.specialize run id (fun _=>rfl) (fun _=>rfl) (fun m=>KeyedSums.output (seedCode m.p t) (R m.p t) (weights m t))
theorem stage (t:ℕ) (tp:0<t):LinearPipeline.Stage Model.source (fun m=>m.input t) (fun m=>scores m t):=
  LinearPipeline.trans (ScoringRows.measured t tp) (LinearPipeline.trans (transactions t tp) (totals t))

end Paper7.NormalBarrier.SparseWalshCI.ScoreWords
#print axioms Paper7.NormalBarrier.SparseWalshCI.ScoreWords.stage

