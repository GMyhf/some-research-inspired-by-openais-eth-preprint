import Paper7.OrdinaryMenuFillCounts
import Paper7.OrdinaryMenuLiteralLoadFiles
import Paper7.OrdinaryMenuLiteralParameters
import Paper7.NormalBarrierOwnedTemplateFiles

/-! Compute the public matrix of class occupancies from the original formula.
Its physical file has one record per column and one per row. Subsequent rank
and select calls read these same records. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NormalBarrier.OwnedTemplateFiles
attribute [local irreducible] Prints Computes
namespace FillFiles.Data

def column(p:FillFiles.Data)(c:Fin p.n):Files.Word:=table (fun r=>tally (p.weight c r))
def raw(p:FillFiles.Data):Files.Word:=pair (pair (tally p.n) (tally p.H)) (table (column p))
theorem raw_width:Num raw n:=(copy raw).first.first
theorem raw_height:Num raw FillFiles.Data.H:=(copy raw).first.second
theorem raw_weight:Num (cellFile raw) (fun z:Cell=>z.1.1.weight z.1.2 z.2):=by
  let S:=cellFile raw
  let z:=copy S
  have whole:=select (fun q:Cell=>q.1.1.column) z.first.first.second (fun q=>q.1.2) z.first.second
  exact select (fun (q:Cell) r=>tally (q.1.1.weight q.1.2 r)) whole Sigma.snd z.second
theorem raw_size:Num raw fresh:=size raw raw_width raw_height raw_weight
end FillFiles.Data
namespace LiteralFiles
def fill(p:Formula):FillFiles.Data:=⟨ar p,64,originalLoad p,baseHeight p⟩
abbrev Col:=(p:Formula)×Fin (fill p).n
abbrev Cell:=(v:Col)×Fin (fill v.1).n
def colSrc:=indexed source (fun p=>(fill p).n)
def fillSrc:=indexed colSrc (fun q:Col=>(fill q.1).n)
def which(q:Cell):Site:=⟨q.1.1,q.2,q.1.2⟩
theorem fill_weight:Num fillSrc (fun q:Cell=>(fill q.1.1).weight q.1.2 q.2):=by
  let z:=copy fillSrc
  exact (z.first.first.both (z.second.both z.first.second)).then_ (load_file.reindex which)
theorem fill_raw:Prints source (fun p=>(fill p).raw):=by
  have dims:Num source (fun p=>(fill p).n):=label_file
  have row:=collect colSrc (fun z:Col=>(fill z.1).n) (fun z i=>tally ((fill z.1).weight z.2 i))
    ((copy colSrc).first.then_ (dims.reindex Sigma.fst)) fill_weight
  exact (dims.both height_file).both (collect source (fun p=>(fill p).n) (fun p=>(fill p).column) dims row)
theorem freshUnits:Num source (fun p=>(fill p).fresh):=fill_raw.then_ (FillFiles.Data.raw_size.reindex fill)
end LiteralFiles
end Paper7.OrdinaryMenuPublic
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.fill_raw
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.freshUnits
