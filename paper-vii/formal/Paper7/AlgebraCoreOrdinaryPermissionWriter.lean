import Paper7.AlgebraBridgeOrdinaryPermissionFile
import Paper7.AlgebraBridgeOrdinaryGraphOps

/-! Rewrite selected original positive permission copies from an
actually supplied adjacency file. The selected-coordinate bitmap and
the unchanged base signs describe a fixed physical subcube. Every
output sign is written at its original loopless-edge/copy ordinal. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open PermissionBridgeOrdinary NativeDfsControl NativeDfsControl.Files
open MainUniform MainUniform.Numbers

structure PermissionWriter where
  base:PermissionFile
  selected:CopyCuts.Port (base.d+1) base.K→Bool
  edge:Fin (base.d+1)→Fin (base.d+1)→Bool

namespace PermissionWriter
def graph (p:PermissionWriter):GraphFile:=⟨p.base.d+1,p.edge⟩
def mask (p:PermissionWriter):Fin (((p.base.d+1)*p.base.d)*p.base.K)→Bool:=
  p.selected ∘ (PermissionFile.names p.base.d p.base.K).symm
def raw (p:PermissionWriter):Word:=pair p.base.raw (pair (table p.mask) p.graph.raw)
def result (p:PermissionWriter):PermissionFile:=
  ⟨p.base.d,p.base.K,p.base.root,fun a=>if p.selected a then p.edge a.1.val.1 a.1.val.2 else p.base.signs a⟩

abbrev At:=Σp:PermissionWriter,Fin (((p.base.d+1)*p.base.d)*p.base.K)
def query (z:At):Word:=pair (raw z.1) (tally z.2.val)
def port (z:At):CopyCuts.Port (z.1.base.d+1) z.1.base.K:=
  (PermissionFile.names z.1.base.d z.1.base.K).symm z.2

theorem row_index (z:At):(port z).1.val.1.val=z.2.val/z.1.base.K/z.1.base.d:=rfl
theorem col_index (z:At):(port z).1.val.2.val=
    GlobalParityPublicArcNames.col (z.2.val/z.1.base.K/z.1.base.d) ((z.2.val/z.1.base.K)%z.1.base.d):=rfl

theorem cell_file:Computes query (fun z=>[z.1.result.bank z.2]):=by
  have src:Computes query query:=(copy query).computes
  have dim:N query (fun z=>z.1.base.d+1):=src.first.first.first
  have copies:N query (fun z=>z.1.base.K):=src.first.first.second.first
  have gap:N query (fun z=>z.1.base.d):=(minus dim (const query 1)).congr (fun z=>by
    dsimp only
    rw [Nat.add_sub_cancel])
  have kp (z:At):0<z.1.base.K:=(port z).2.pos
  have dp (z:At):0<z.1.base.d:=by
    have h:=z.2.isLt
    by_contra no
    have zero:z.1.base.d=0:=by omega
    simp only [zero,Nat.mul_zero,Nat.zero_mul,not_lt_zero'] at h
  have arcIndex:N query (fun z=>z.2.val/z.1.base.K):=quot src.second copies kp
  have row:N query (fun z=>(port z).1.val.1.val):=
    (quot arcIndex gap dp).congr (fun z=>congrArg tally (row_index z).symm)
  have slot:N query (fun z=>(z.2.val/z.1.base.K)%z.1.base.d):=rem_ arcIndex gap dp
  have col:N query (fun z=>(port z).1.val.2.val):=by
    apply (chooseN (lt_ slot row) slot (plus slot (const query 1))).congr
    intro z
    dsimp only
    rw [col_index]
    simp only [GlobalParityPublicArcNames.col,decide_eq_true_eq,row_index]
  have newBit:=GraphFile.read_edge query (fun z=>z.1.graph) src.first.second.second
    (fun z=>(port z).1.val.1) (fun z=>(port z).1.val.2) row col
  have oldBit:=table_read (fun z:At=>((z.1.base.d+1)*z.1.base.d)*z.1.base.K)
    (fun z=>z.1.base.bank) Sigma.snd src.second src.first.first.second.second.second
  have chosen:=table_read (fun z:At=>((z.1.base.d+1)*z.1.base.d)*z.1.base.K)
    (fun z=>z.1.mask) Sigma.snd src.second src.first.second.first
  apply (Loops.choose chosen newBit oldBit).congr
  intro z
  change (if z.1.selected (port z) then [z.1.edge (port z).1.val.1 (port z).1.val.2]
    else [z.1.base.signs (port z)])=
    [if z.1.selected (port z) then z.1.edge (port z).1.val.1 (port z).1.val.2 else z.1.base.signs (port z)]
  cases z.1.selected (port z) <;>rfl

theorem original:Computes raw (fun p=>p.result.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have dim:N raw (fun p=>p.base.d+1):=src.first.first
  have copies:N raw (fun p=>p.base.K):=src.first.second.first
  have gap:N raw (fun p=>p.base.d):=(minus dim (const raw 1)).congr (fun p=>by
    dsimp only
    rw [Nat.add_sub_cancel])
  have count_:N raw (fun p=>((p.base.d+1)*p.base.d)*p.base.K):=mul (mul dim gap) copies
  have bank:=table_write raw (fun p=>((p.base.d+1)*p.base.d)*p.base.K)
    (fun p=>p.result.bank) count_ cell_file
  exact dim.both (copies.both (src.first.second.second.first.both bank))

end PermissionWriter
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.PermissionWriter.original
