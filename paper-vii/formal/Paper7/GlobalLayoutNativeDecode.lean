import Paper7.GlobalLayoutFixedGeometry
import Paper7.GlobalLayoutCompleteFile

/-! The chosen native format has an ordinary decoder too. The decoder
reads one returned row per retained physical point, runs Lagrange on the
supplied ordinate block, concatenates its Hermite records, and recovers
the original root word. It never reselects a layout or computes a probe. -/
noncomputable section
namespace Paper7.GlobalLayout.NativeDecode
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsActive NativeDfsActive.History
open NativeDfsOrigin.Table WordClass.Physical NormalBarrier.QuotientRecovery
attribute [local irreducible] Prints Computes

def selected (a:FixedReply.Root):List FixedReply.Ix:=
    ((List.finRange (PublicSweep.N a.level)).filter (fun i=>PublicSweep.kept (FixedReply.ix ⟨a,i⟩))).map (fun i=>⟨a,i⟩)
def rows (i:FixedReply.Ix):=PublicHermite.record_ FixedReply.Root.level i

theorem select {I T:Type} (xs:List I) (b:I→Bool) (f:I→List T):
    xs.flatMap (fun i=>if b i then f i else [])=(xs.filter b).flatMap f:=by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>cases h:b i <;>simp [h,ih]

theorem spelling (a:FixedReply.Root):FixedReply.data a=FoldFiles.frames ((selected a).map FixedReply.row):=by
  unfold FixedReply.data FixedReply.emitted selected
  rw [Addresses.flat,List.flatMap_map,List.flatMap_map,select];rfl

theorem unroll (a:FixedReply.Root):(selected a).flatMap rows=recordFile a.level.rs:=by
  rw [←PublicSweep.stream];unfold selected;rw [List.flatMap_map]
  exact (select _ (fun i=>PublicSweep.kept (FixedReply.ix ⟨a,i⟩)) (fun i=>rows ⟨a,i⟩)).symm

theorem entry:Prints FixedReply.row rows:=by
  have adapt:Prints FixedReply.row (fun i=>pair (PublicLagrange.raw (FixedReply.point i)) (PublicLagrange.sampled (FixedReply.point i)).data):=by
    apply (copy FixedReply.row).congr;intro i
    exact congrArg (pair _) (PublicLagrange.spelling _)
  exact adapt.then_ (PublicHermite.local_file FixedReply.Root.level)

theorem concat {A B:Type} (src:A→Word) (xs:A→List B) (code out:B→Word) (listed:Prints src (fun a=>FoldFiles.frames ((xs a).map code)))
    (worker:Prints code out):Prints src (fun a=>(xs a).flatMap out):=by
  let n:=fun a=>(xs a).length
  let s:=indexed src n
  let q:=fun p:Σa,Fin (n a)=>(xs p.1)[p.2]
  have len:Prints src (fun a=>tally (n a)):=(frame_count listed).congr (by intro a;exact congrArg tally (by exact List.length_map (f:=code)))
  let ix (p:Σa,Fin (n a)):Fin (((xs p.1).map code).length):=⟨p.2.val,by simp only [List.length_map];exact p.2.isLt⟩
  have one:Prints s (code∘q):=by
    apply (item ((copy s).first.then_ (listed.reindex Sigma.fst)) ix (copy s).second).congr
    intro p;simp only [ix,List.getElem_map,Fin.getElem_fin,Function.comp_apply,q]
  apply (ChoiceGrid.collect src n (fun a j=>out ((xs a)[j])) len (one.then_ (worker.reindex q))).congr
  intro a;exact CNFPad.from_list (xs a) out

theorem rootWord:Prints FixedGeometry.reply (fun a=>a.level.before.file):=by
  let s:=FixedGeometry.reply
  have listed:Prints s (fun a=>FoldFiles.frames ((selected a).map FixedReply.row)):=(copy s).second.second.congr spelling
  have table:Prints s (fun a=>recordFile a.level.rs):=(concat s selected FixedReply.row rows listed entry).congr unroll
  have header_:Prints s (fun a=>a.level.z.file):=(copy s).second.first.second
  exact (header_.both table).then_ (Capped.totalize (PublicHermite.decode FixedReply.Root.level))
end Paper7.GlobalLayout.NativeDecode
#print axioms Paper7.GlobalLayout.NativeDecode.rootWord
