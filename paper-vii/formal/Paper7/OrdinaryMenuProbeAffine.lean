import Paper7.OrdinaryMenuProbePorts
import Paper7.OrdinaryMenuProbeMatrix

/-! Only the row and column addresses and the public mesh node occur in a
packet descriptor. At execution the guessed original X and Y bits supply
all column flags and the independent choice of the affine row literal. -/
noncomputable section
namespace Paper7.OrdinaryMenuProbe
open NormalBarrier.QuotientRecovery
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf.RingFiles NativeBinary
open NativeDfsLagrange.Original PermissionModulusSchedule NativePackets NativeNetwork NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordClass.Physical
attribute [local irreducible] Prints PermissionModulusLift.lifted
structure Affine where
  field:Probe.Data
  a:ℕ
  B:ℕ
  G:Layout a B
  t:FinitePrecision.Word (a+1)
  p:Fin B
  i:Fin (G.rows p)
  n:ℕ
  col:Fin (G.cols p)→Fin n
  row:Fin n
namespace Affine
def rowIndexFile (z:Affine):Files.Word:=(BitStream.low (z.a+1) (z.G.rowSlot z.p z.i).val []).reverse++
  NativeMoment.indexFile (z.a+1) (z.G.cols z.p) (NativeMatrixRow.natFile (fun j=>(z.G.colSlot z.p j).val))
def counts (z:Affine):Fin 7→ℕ:=![z.field.w,z.field.ell,z.field.n,z.a,2^z.a,z.t.val,z.G.cols z.p]
def names (z:Affine):=FoldFiles.frames (List.ofFn (fun i=>tally (z.col i).val))
def spec (z:Affine):=pair (pair (tuple z.counts) (pair z.rowIndexFile z.field.source))
  (pair z.names (pair (tally z.row.val) (tally (degree z.field.s))))
abbrev Draw:=Σz:Affine,Fin z.n→Bool
def Draw.source (v:Draw):=pair v.1.spec (List.ofFn v.2)
def Draw.ports (v:Draw):Ports:=⟨v.1.n,v.1.G.cols v.1.p,v.1.col,v.2⟩
def Draw.term (v:Draw):Row:=⟨v.1.field,v.1.a,v.1.B,v.1.G,v.1.t,v.1.p,v.1.i,v.2∘v.1.col⟩
theorem front (v:Draw):v.1.rowIndexFile++v.ports.answer=v.term.tags:=by
  have flags:v.ports.answer=NativeMoment.flagFile (v.1.G.cols v.1.p) (NativeMatrixRow.boolFile (v.2∘v.1.col)):=by
    unfold Ports.answer NativeMoment.flagFile
    apply congrArg List.ofFn;funext j
    change v.2 (v.1.col j) = (if h:j.val<v.1.G.cols v.1.p then (v.2∘v.1.col) ⟨j.val,h⟩ else false)
    rw [dif_pos (show j.val<v.1.G.cols v.1.p from j.isLt)];rfl
  unfold rowIndexFile Draw.term Row.tags NativeMatrixRow.sourceFile
  rw [flags,List.append_nil,List.append_assoc]
theorem original:Prints Draw.source (fun v=>v.term.source):=by
  let p:=copy Draw.source
  have bits:Prints Draw.source (fun v=>v.ports.answer):=
    (p.first.second.first.both p.second).then_ (Ports.read.reindex Draw.ports)
  have tags:Prints Draw.source (fun v=>v.term.tags):=(p.first.first.second.first.append bits).congr front
  exact p.first.first.first.both (tags.both p.first.first.second.second)
def Draw.result (v:Draw):Element v.1.field.s v.1.field.w v.1.field.ell:=if v.2 v.1.row then v.term.weight else 1-(show Element v.1.field.s v.1.field.w v.1.field.ell from v.term.weight)
theorem actual:Prints Draw.source (fun v=>block v.1.field.s v.1.field.w v.1.field.ell v.result):=by
  let p:=copy Draw.source
  have bit:=ProbeRow.bitAt Draw.source (fun v=>v.1.n) (fun v=>v.2) (fun v=>v.1.row) p.second p.first.second.second.first
  apply ProbeLiteral.computed (fun v:Draw=>v.1.field.s) (fun v=>v.1.field.w) (fun v=>v.1.field.ell) (fun v=>v.term.weight)
    (fun v=>v.2 v.1.row) Draw.source (original.then_ ((Row.header 0).reindex Draw.term))
    (original.then_ ((Row.header 1).reindex Draw.term)) p.first.second.second.second bit
  exact original.then_ (Row.actual.reindex Draw.term)
end Affine
end Paper7.OrdinaryMenuProbe
#print axioms Paper7.OrdinaryMenuProbe.Affine.actual
