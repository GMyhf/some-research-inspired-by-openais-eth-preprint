import Paper7.NormalBarrierSparseWalshCITapeOutputDigits

/-! Scan the true last model on its real port. Each retained terminal
row is unpadded and zero-tested on its own signed word; the zero
frequency is independently extracted for the accepting count. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.OutputStreams
open QuadraticVerifier QuotientRecovery TapeSeed MomentRows SparseRounds PhysicalRounds RecoveredPairs OutputDigits
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
def last (a:Problem) (t:ℕ) (tp:0<t):=PhysicalRounds.model a t tp (rounds a.p)
def jobs (a:Problem) (t:ℕ) (tp:0<t):=(keys a t tp).map (fun x=>(⟨a.p,x⟩:Entry))
def packed (a:Problem) (t:ℕ) (tp:0<t):=Scratch.Map.records ((jobs a t tp).map (file t))
def measured (a:Problem) (t:ℕ) (tp:0<t):=(last a t tp).input t
def rec {n:ℕ} (v:X n×ℤ):=Files.pair (ShiftVector.bytes v.1) (signed n v.2)
def spectrum (a:Problem) (t:ℕ) (tp:0<t):=Scratch.Map.records ((pairs a t tp).map rec)
theorem input (a:Problem) (t:ℕ) (tp:0<t):((last a t tp).state t).modelRows=(jobs a t tp).map (file t) := by
  unfold ResidualRows.State.modelRows ResidualRows.State.terms jobs RecoveredPairs.keys
  simp only [List.map_map];apply List.map_congr_left;intro v hv
  have e:=itemValue a t tp v hv;rcases v with ⟨x,z⟩
  change z=target a.p.c x at e;subst z;rfl
theorem modelOnly (t:ℕ) (tp:0<t):LinearPipeline.Stage Problem.source (fun a=>measured a t tp) (fun a=>packed a t tp) := by
  obtain ⟨l,r⟩:=ResidualRows.short_ t tp
  have h:=MarkedRows.half (@ResidualRows.State.source t) (@ResidualRows.State.bankRows t) (@ResidualRows.State.modelRows t) l r true
  exact LinearPipeline.specialize h (fun (a:Problem)=>(last a t tp).state t) (fun _=>rfl) (fun _=>rfl)
    (fun a=>congrArg Scratch.Map.records (input a t tp))
theorem originalOnly (t:ℕ) (tp:0<t):LinearPipeline.Stage Problem.source (fun a=>measured a t tp) (fun a=>MomentRows.bank a.p t) := by
  obtain ⟨l,r⟩:=ResidualRows.short_ t tp
  have h:=MarkedRows.half (@ResidualRows.State.source t) (@ResidualRows.State.bankRows t) (@ResidualRows.State.modelRows t) l r false
  exact LinearPipeline.specialize h (fun (a:Problem)=>(last a t tp).state t) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
theorem small (t:ℕ) (tp:0<t):MarkedRows.compact Problem.source (fun a=>(jobs a t tp).map (file t)) := by
  obtain ⟨_,r⟩:=ResidualRows.short_ t tp
  obtain ⟨C,e,fit⟩:=r;refine ⟨C,e,?_⟩;intro a s h
  exact fit ((last a t tp).state t) s ((input a t tp).symm ▸ h)
def write (r:Entry):=if target r.p.c r.x=0 then [] else Scratch.Map.record (OutputDigits.row r)
def listSpec (t:ℕ):MapRows.Spec Entry:=⟨file t,fun _=>[],write⟩
theorem serial (t:ℕ):Computes (file t) write := by
  apply (Loops.choose (nonzero_match t) (constant _ []).computes (TapeGroup.boxed (data t))).congr
  intro r;simp only [write,decide_eq_true_eq,Function.comp_apply]
theorem generic {I:Type} (keep:I→Bool) (row_:I→Word) (xs:List I):
    xs.flatMap (fun i=>if keep i then Scratch.Map.record (row_ i) else [])=Scratch.Map.records ((xs.filter keep).map row_) := by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>cases flag:keep i <;>simp [flag,ih,Scratch.Map.records] at *
theorem writing (p:Origin) (xs:List (X p.v)):
    (xs.map (fun x=>(⟨p,x⟩:Entry))).flatMap write=
    Scratch.Map.records (((xs.filter (fun x=>decide (target p.c x≠0))).map (RecoveredPairs.pair p)).map rec) := by
  let keep:=fun x=>decide (target p.c x≠0)
  let emit:=rec∘RecoveredPairs.pair p
  have eq_ (i:X p.v):write ⟨p,i⟩=(if keep i then Scratch.Map.record (emit i) else []):=by
    by_cases h:target p.c i=0 <;>simp [write,keep,h,emit,rec,RecoveredPairs.pair,OutputDigits.row,freq,OutputDigits.value]
  simp only [List.flatMap_map,List.map_map];refine (congrArg (fun f=>xs.flatMap f) (funext eq_)).trans (generic keep emit xs)
theorem list (t:ℕ) (tp:0<t):LinearPipeline.Stage Problem.source (fun a=>packed a t tp) (fun a=>spectrum a t tp) := by
  let scan:=MarkedRows.mapped Problem.source (listSpec t) (fun a=>jobs a t tp) (constant _ []).computes (serial t) (small t tp)
  exact LinearPipeline.specialize scan id (fun _=>rfl) (fun _=>rfl) (fun a=>(MarkedRows.items (listSpec t) _ (fun _=>rfl)).trans (writing a.p (keys a t tp)))

theorem bytes_inj (w:ℕ):Function.Injective (@ShiftVector.bytes w):=by
  intro x y h;have e:=List.ofFn_injective h;funext i;exact Triangular.bit_inj (congrFun e i)
theorem isOrigin (t:ℕ):Computes (file t) (fun r=>[decide (r.x=0)]) := by
  let s:=file t
  have bytes:Computes s (fun r=>ShiftVector.bytes r.x):=(Files.copy s).computes.first.second
  have wide: N s (fun r=>r.p.v):=(OutputDigits.source t).then_ (padded_.reindex Entry.p)
  have blank:Computes s (fun r=>ShiftVector.bytes (0:X r.p.v)):=by
    have h:=TapeSeed.collect_bits s (fun r=>r.p.v) (fun _ _=>false) wide (constant _ [false]).computes
    exact h.congr (fun r=>congrArg List.ofFn (funext (fun _=>by change false=RankReduction.Tape.bit (0:QuadraticVerifier.F);decide)))
  apply (MeasurementVector.equal_ bytes blank).congr
  intro r;apply congrArg List.singleton;apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];exact (bytes_inj _).eq_iff
def pick (r:Entry):=if r.x=0 then value r else []
def pickSpec (t:ℕ):MapRows.Spec Entry:=⟨file t,fun _=>[],pick⟩
theorem pick_ (t:ℕ):Computes (file t) pick := by
  apply (Loops.choose (isOrigin t) (signed_ t) (constant _ []).computes).congr;intro r;simp only [pick,decide_eq_true_eq]
theorem selected {I:Type} [DecidableEq I] (val:I→Word) (i:I) (xs:List I) (un:xs.Nodup):
    xs.flatMap (fun x=>if x=i then val x else [])=(if i∈xs then val i else []) := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    obtain ⟨fresh,tail⟩:=List.nodup_cons.mp un
    by_cases eq_:x=i
    · subst x;simp [ih tail,fresh]
    · simp [ih tail,eq_,Ne.symm eq_]
def opt (a:Problem) (t:ℕ) (tp:0<t):=if (0:X a.p.v)∈keys a t tp then signed a.p.n (coeff a.p 0) else []
theorem picked (a:Problem) (t:ℕ) (tp:0<t):(jobs a t tp).flatMap pick=opt a t tp:=by
  unfold jobs;rw [List.flatMap_map];exact selected (fun x=>signed a.p.n (coeff a.p x)) 0 (keys a t tp) (iter a t tp (rounds a.p)).unique
theorem optional (t:ℕ) (tp:0<t):LinearPipeline.Stage Problem.source (fun a=>packed a t tp) (fun a=>opt a t tp) := by
  let scan:=MarkedRows.mapped Problem.source (pickSpec t) (fun a=>jobs a t tp) (constant _ []).computes (pick_ t) (small t tp)
  exact LinearPipeline.specialize scan id (fun _=>rfl) (fun _=>rfl) (fun a=>(MarkedRows.items (pickSpec t) _ (fun _=>rfl)).trans (picked a t tp))
end Paper7.NormalBarrier.SparseWalshCI.OutputStreams
#print axioms Paper7.NormalBarrier.SparseWalshCI.OutputStreams.list
#print axioms Paper7.NormalBarrier.SparseWalshCI.OutputStreams.optional
