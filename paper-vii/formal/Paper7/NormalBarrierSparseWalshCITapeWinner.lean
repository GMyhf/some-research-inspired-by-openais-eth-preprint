import Paper7.NormalBarrierSparseWalshCITapeScoreExact
import Paper7.NormalBarrierSparseWalshCITapeSortRows

/-! Select an actual minimum of the physically computed signed sketch
scores. Only the nonnegative binary score words are sort keys. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.ScoreWinner
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows RankRow
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation SparseRounds ScoreWords
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
attribute [local irreducible] ScoreWords.amount ScoreWords.keys

theorem mapped {I J:Type} (key:J→Word) (tag:I→J) (xs:List I) (n:ℕ):
    TypedSort.order key (xs.map tag) n=(TypedSort.order (key∘tag) xs n).map tag := by
  induction n with
  | zero=>rfl
  | succ j ih=>simp only [TypedSort.order,ih,List.map_append,List.filter_map,TypedSort.bit,Function.comp_def]
structure Entry (t:ℕ) where
  p:Origin
  s:Fin (seeds p t)
  score:ℤ
def key {t:ℕ} (r:Entry t):=SignedGroup.word (R r.p t) r.score
def name {t:ℕ} (r:Entry t):=label r.p t r.s
def file {t:ℕ} (r:Entry t):=Files.pair (name r) (key r)
def entry (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):Entry t:=⟨m.p,s,amount m t s⟩
def ranked (m:Model) (t:ℕ):=TypedSort.order (key∘entry m t) (ScoreWords.keys m t) (R m.p t)
def winner (m:Model) (t:ℕ):=(ranked m t).headD ⟨0,Nat.two_pow_pos _⟩
theorem all_ (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):s∈ScoreWords.keys m t:=by
  unfold ScoreWords.keys;exact (KeyedSums.occurs (seedCode m.p t) _ s).2 (ScoreWords.occurs m t s)
theorem present (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):s∈ranked m t:= (TypedSort.perm _ _ _).mem_iff.mpr (all_ m t s)
theorem numeric (w:ℕ) (z:ℤ) (pos:0≤z) (fits:z.natAbs<2^w):TypedSort.value w (SignedGroup.word w z)=z.natAbs := by
  have eq_:z=(z.natAbs:ℤ):=by rw [Int.natCast_natAbs,abs_of_nonneg pos]
  unfold SignedGroup.word
  conv_lhs=>rw [eq_,Int.cast_natCast,encode_cast]
  rw [TypedSort.numeric,Nat.mod_eq_of_lt fits]
theorem scoreVal (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):TypedSort.value (R m.p t) (key (entry m t s))=(amount m t s).natAbs :=
  by
    simp only [key,entry];exact numeric (R m.p t) (amount m t s) (nonnegative m t s) (room m t s)
theorem smallest (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):amount m t (winner m t)≤amount m t s := by
  have order:(ranked m t).Pairwise (fun i j=>(amount m t i).natAbs≤(amount m t j).natAbs):=by
    apply (TypedSort.increasing _ _ _).imp;intro a b h;simpa only [Function.comp_apply,scoreVal] using h
  have mem:=present m t s
  have min_:(amount m t (winner m t)).natAbs≤(amount m t s).natAbs:=by
    unfold winner;cases eq_:ranked m t with
    | nil=>rw [eq_] at mem;exact (List.not_mem_nil mem).elim
    | cons a xs=>
      rw [eq_] at order mem
      obtain same|later:=List.mem_cons.mp mem
      · subst s;exact le_rfl
      · exact (List.pairwise_cons.mp order).1 s later
  have a:=nonnegative m t (winner m t);have b:=nonnegative m t s;omega
theorem by_score (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):Decoding.proposedScore (H m.p t) m.p.k (addresses (m.p.B t))
    (target m.p.c) (ModelProjection.read m.xs) (winner m t)≤Decoding.proposedScore (H m.p t) m.p.k (addresses (m.p.B t))
    (target m.p.c) (ModelProjection.read m.xs) s:=by
  have h:=smallest m t s;rw [ScoreWords.actual,ScoreWords.actual] at h;exact h

def rows (m:Model) (t:ℕ):=(ScoreWords.keys m t).map (entry m t)
def labels (m:Model) (t:ℕ):=(ranked m t).map (label m.p t)
theorem labelWidth {α:Type} {s:α→Word} {p:α→Origin} (t:ℕ) (held:Computes s (Origin.source∘p)):
    N s (fun a=>tagSize (p a) t):=plus (plus (mul (const s 2) (ShortFiles.length_ held)) (held.then_ ((order_ t).reindex p))) (const s 1)
def bound (m:Model) (t:ℕ):=tagSize m.p t+R m.p t
theorem root:Computes Model.source (Origin.source∘Model.p):=(Files.copy Model.source).computes
theorem small (t:ℕ):MarkedRows.compact Model.source (fun m=>(rows m t).map file):=by
  apply MarkedRows.bounded (plus (plus (mul (const Model.source 2) (labelWidth t root)) (R_ t root)) (const Model.source 1));intro m r hr
  obtain ⟨a,ma,rfl⟩:=List.mem_map.mp hr;obtain ⟨i,_,rfl⟩:=List.mem_map.mp ma
  simp only [file,name,key,entry,NativeDfsLeaf.Product.pair_size,label_size,SignedGroup.word,encode_length];exact le_rfl
theorem nonempty (m:Model) (t:ℕ):rows m t≠[]:=by
  intro zero;have h:=all_ m t ⟨0,Nat.two_pow_pos _⟩;rw [List.map_eq_nil_iff.mp zero] at h;exact List.not_mem_nil h
theorem uniform (m:Model) (t:ℕ) (r:Entry t) (hr:r∈rows m t):(key r).length=R m.p t:=by
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hr;exact encode_length ..
theorem fits (m:Model) (t:ℕ) (r:Entry t) (hr:r∈rows m t):(name r).length≤bound m t:=by
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hr;rw [show (name (entry m t i)).length=tagSize m.p t from label_size ..];exact Nat.le_add_right ..
theorem scoreFile (m:Model) (t:ℕ):Scratch.Map.records ((rows m t).map file)=scores m t:=by
  simp only [rows,scores,List.map_map,Function.comp_def,file,entry,key,name]
theorem nameFile (m:Model) (t:ℕ):Scratch.Map.records ((TypedSort.order key (rows m t) (R m.p t)).map name)=Scratch.Map.records (labels m t):=by
  unfold rows;rw [mapped,List.map_map];rfl
theorem ordered (t:ℕ):LinearPipeline.Stage Model.source (fun m=>scores m t) (fun m=>Scratch.Map.records (labels m t)) := by
  have run:=SortRows.stage Model.source (@file t) key name (fun m=>rows m t) (fun m=>R m.p t) (fun m=>bound m t)
    (Files.copy (@file t)).computes.second (Files.copy (@file t)).computes.first (small t)
    (plus (labelWidth t root) (R_ t root)) (fun _=>Nat.le_add_left ..) (fun m=>nonempty m t) (fun m=>uniform m t) (fun m=>fits m t)
  exact LinearPipeline.specialize run id (fun _=>rfl) (fun m=>scoreFile m t) (fun m=>nameFile m t)
theorem smallLabels (t:ℕ):MarkedRows.compact Model.source (fun m=>labels m t):=by
  apply MarkedRows.bounded (labelWidth t root);intro m r hr
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hr;exact (label_size ..).le
theorem live (m:Model) (t:ℕ):ranked m t≠[]:=by
  intro e;have h:=present m t ⟨0,Nat.two_pow_pos _⟩;rw [e] at h;exact List.not_mem_nil h
theorem head (m:Model) (t:ℕ):(labels m t).headD []=label m.p t (winner m t):=by
  unfold labels winner;cases z:ranked m t with | nil=>exact (live m t z).elim | cons _ _=>rfl
theorem pick (t:ℕ):LinearPipeline.Stage Model.source (fun m=>Scratch.Map.records (labels m t)) (fun m=>Scratch.Map.record (label m.p t (winner m t))) := by
  have pos (m:Model):labels m t≠[]:=by intro nil;unfold labels at nil;exact live m t (List.map_eq_nil_iff.mp nil)
  have run:=SortRows.firstStage Model.source (fun m=>labels m t) (smallLabels t) pos
  exact LinearPipeline.specialize run id (fun _=>rfl) (fun _=>rfl) (fun m=>congrArg Scratch.Map.record (head m t))
theorem machine (t:ℕ) (tp:0<t):LinearPipeline.Stage Model.source (fun m=>m.input t) (fun m=>Scratch.Map.record (label m.p t (winner m t))):=
  LinearPipeline.trans (ScoreWords.stage t tp) (LinearPipeline.trans (ordered t) (pick t))
end Paper7.NormalBarrier.SparseWalshCI.ScoreWinner
#print axioms Paper7.NormalBarrier.SparseWalshCI.ScoreWinner.machine
#print axioms Paper7.NormalBarrier.SparseWalshCI.ScoreWinner.by_score

