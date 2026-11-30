import Paper7.GlobalLayoutPointMeaning
import Paper7.NativeDfsOriginTableContraction
import Paper7.GenericNativeFileMap
import Paper7.NativeValueTotalFile

/-! A single ordinary postprocessor maps the physically framed public
rows, then invokes the original tapered Hermite table machine. Each
worker's input contains the row header, chosen points and complete
sample words only. -/
noncomputable section
namespace Paper7.GlobalLayout.CompleteFile
open NativeDfsControl NativeDfsControl.Files NativeOrder NativeNetwork NativeDfsOrigin NativeDfsOrigin.Table NativeMesh NativeBudget
open NativeBinary FinitePrecision PermissionCoordinateInput TruncatedProbeMenu NativeCauchy NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped Classical BigOperators
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 800000
structure Work where
  params:Fin 11→ℕ
  local_:PointRead.Job
def head (r:Work):Files.Word:=rawSource (by decide:11≤252) r.params []
def request (r:Work):Files.Word:=pair (head r) (PointRead.file r.local_)
def result (r:Work):Files.Word:=rawSource (by decide:11≤252) r.params (PointRead.word r.local_)
theorem worker:Prints request result:=by
  have h:Prints request head:=(copy request).first
  have f (i:Fin 11):Prints request (fun r=>tally (r.params i)):=h.then_ (rawTerm (by decide) Work.params (fun _=>[]) (.var i))
  have s:Prints request (fun r=>PointRead.word r.local_):=(copy request).second.then_ (PointRead.printed.reindex Work.local_)
  exact frame request (by decide) Work.params _ f s
abbrev I:=Words.Instance
def parent (a:I):Parent:=originalParent (Words.G a) (a.p+1) 1 (Nat.succ_pos _)
def rows (a:I):List (NativeDfsOrigin.Row (Words.G a).a (Words.G a).u (NativePackets.wires (Words.G a).F.P)):=
    (ordered (parent a) (fun _ _=>0)).map Entry.row
def item_ (a:I) (r:Words.Row a):Work:=⟨(⟨r,fun _=>0⟩:Entry (parent a)).params,Words.task a r⟩
def jobs (a:I):List Work:=(rows a).map (item_ a)
abbrev Media:=Files.Word×List Work
def medium (a:I):Media:=((parent a).source,jobs a)
def physical:=GenericNative.FileMap.source (Prod.fst:Media→Files.Word) Prod.snd request
def file (a:I):Files.Word:=physical (medium a)
def values (a:I):Values (parent a):=fun r _=>PointRead.scalar (Words.task a r)
def problem (a:I):Problem:=⟨parent a,ordered (parent a) (values a)⟩
theorem entries (a:I):FoldFiles.frames ((jobs a).map result)=recordFile (problem a).entries:=by
  have item (r:Words.Row a):result (item_ a r)=(⟨r,values a r⟩:Entry (parent a)).source:=by
    unfold result item_ Entry.source
    congr 1
    change PointRead.word (Words.task a r)=words (Words.width a r.1) 1 _
    simp [PointRead.word,words,values];rfl
  have join (ls:List (Entry (parent a))):recordFile ls=FoldFiles.frames (ls.map Entry.source):=by
    induction ls with | nil=>rfl | cons h t ih=>simp only [recordFile,List.map_cons,FoldFiles.frames,ih]
  rw [join];apply congrArg FoldFiles.frames
  simp only [jobs,rows,problem,ordered,List.map_flatten,List.map_ofFn,Function.comp_def]
  simp_rw [item]

abbrev ctx:Media→Files.Word:=Prod.fst
abbrev ls:Media→List Work:=Prod.snd
def get (p:GenericNative.FileMap.At ls):Work:=(ls p.1)[p.2]

theorem mapped {β:Type} (code val:β→Files.Word) (work:Prints code val):
    Prints (GenericNative.FileMap.source (Prod.fst:Files.Word×List β→Files.Word) Prod.snd code)
      (fun a:Files.Word×List β=>FoldFiles.frames (a.2.map val)):=by
  let cs:=Prod.fst (α:=Files.Word) (β:=List β)
  let ls_:=Prod.snd (α:=Files.Word) (β:=List β)
  let sel:=fun p:GenericNative.FileMap.At ls_=>(ls_ p.1)[p.2]
  have raw:=snd_ (fun p:GenericNative.FileMap.At ls_=>cs p.1) (fun p=>code (sel p))
  have run:=GenericNative.FileMap.map_file cs ls_ code (val∘sel) (raw.then_ (work.reindex sel))
  apply run.congr;intro a;apply congrArg FoldFiles.frames
  exact List.ofFn_eq_map.symm.trans (List.ofFn_getElem_eq_map a.2 val)

theorem collected:Prints physical (fun a:Media=>FoldFiles.frames (a.2.map result)):=mapped request result worker

theorem prepare:Prints file (fun a=>(problem a).source):=by
  have raw:Prints physical ctx:=fst_ ctx (fun a:Media=>FoldFiles.frames (a.2.map request))
  have data:Prints file (fun a=>recordFile (problem a).entries):=(collected.reindex medium).congr entries
  exact (raw.reindex medium).both data

theorem postprocess:Prints file (fun a=>(problem a).output):=by
  have stmt:Computes Problem.source Problem.output:=by unfold Computes;exact Problem.ordinary
  exact prepare.then_ (NativeValueOracle.Capped.totalize (stmt.reindex problem))

theorem original (a:I) (legal:Relation.Legal (Words.D a) a.p a.z) (n:ℕ) (plain:contraction a.N=(n:Coeff a.f a.ell)):
    (problem a).output=encode (a.p+1) (n:FinitePrecision.Word (a.p+1)):=by
  let D:=Words.D a;let G:=Words.G a;let b:=Words.b a;let j:=Words.zero_ a
  have comm:D.embed.comp (algebraMap Base (Coeff a.f a.ell))=(algebraMap ℚ (QCoeff a.f a.ell)).comp rationalMap:=
    D.rational
  have calc_:=original_coordinate D G (toRational_injective a.hm a.ell) comm b j (a.p+1)
    (fun i=>PointRead.scalar (Words.task a i)) (Words.scalar a legal)
  have acc:(problem a).accumulator 0=∑i:Words.Row a,multiplier (parent a).B (a.p+1) (numerator i) (denominator i)*
      ((PointRead.scalar (Words.task a i)).val:FinitePrecision.Word ((parent a).B+(a.p+1))):=original_sum (parent a) (values a) 0
  have single:publicShift (a.p+1) (parent a).B ((problem a).accumulator 0)=(n:FinitePrecision.Word (a.p+1)):=by
    rw [acc];apply calc_.2.trans
    rw [plain];change reduce _ ((Words.b a).repr (n:Coeff a.f a.ell) (Words.zero_ a))=_
    exact (congrArg (reduce (a.p+1)) (NativeOrder.scalar_coordinate a.hm (Words.hd a) a.hl n)).trans (map_natCast ..)
  change words (a.p+1) 1 (fun i=>publicShift (a.p+1) (parent a).B ((problem a).accumulator i))=_
  simp [words,single]
end Paper7.GlobalLayout.CompleteFile
#print axioms Paper7.GlobalLayout.CompleteFile.original
#print axioms Paper7.GlobalLayout.CompleteFile.postprocess
