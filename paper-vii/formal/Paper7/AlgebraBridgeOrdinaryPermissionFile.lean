import Paper7.AlgebraBridgeOrdinaryTerminal
import Paper7.GlobalParityPublicArcNames

/-! The original positive permission signs are read in explicit
loopless edge order and then copy order. Every lookup uses the closed
physical ordinal; no arbitrary enumeration or adjacency oracle is input. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

structure PermissionFile where
  d:ℕ
  K:ℕ
  root:Fin (d+1)
  signs:CopyCuts.Port (d+1) K→Bool

namespace PermissionFile
def names (d K:ℕ):CopyCuts.Port (d+1) K≃Fin (((d+1)*d)*K):=
  (Equiv.prodCongr (GlobalParityPublicArcNames.number d) (Equiv.refl (Fin K))).trans finProdFinEquiv

theorem index_ {d K:ℕ} (p:CopyCuts.Port (d+1) K):
    (names d K p).val=p.2.val+K*(p.1.val.1.val*d+GlobalParityPublicArcNames.slot p.1.val.1.val p.1.val.2.val):=by
  change p.2.val+K*(GlobalParityPublicArcNames.number d p.1).val=_
  rw [GlobalParityPublicArcNames.index_]

def bank (p:PermissionFile):Fin (((p.d+1)*p.d)*p.K)→Bool:=p.signs∘(names p.d p.K).symm
def raw (p:PermissionFile):Word:=pair (tally (p.d+1))
  (pair (tally p.K) (pair (tally p.root.val) (table p.bank)))
def graph (p:PermissionFile):GraphFile:=⟨p.d+1,PermissionBridgeTerminal.originalGraph p.signs⟩
def query (p:PermissionFile):ReachQuery:=⟨p.graph,p.root⟩

abbrev PortQuery:=Σp:PermissionFile,CopyCuts.Port (p.d+1) p.K
def portSource (p:PortQuery):Word:=pair p.1.raw
  (pair (tally p.2.1.val.1.val) (pair (tally p.2.1.val.2.val) (tally p.2.2.val)))

theorem port_file:Computes portSource (fun p=>[p.1.signs p.2]):=by
  have src:Computes portSource portSource:=(copy portSource).computes
  have n:N portSource (fun p=>p.1.d+1):=src.first.first
  have K:N portSource (fun p=>p.1.K):=src.first.second.first
  have row:N portSource (fun p=>p.2.1.val.1.val):=src.second.first
  have col:N portSource (fun p=>p.2.1.val.2.val):=src.second.second.first
  have copy_:N portSource (fun p=>p.2.2.val):=src.second.second.second
  have slot_:=chooseN (lt_ col row) col (minus col (const portSource 1))
  have edge:=plus (mul row (minus n (const portSource 1))) slot_
  have ordinal:N portSource (fun p=>(names p.1.d p.1.K p.2).val):=by
    apply (plus copy_ (mul K edge)).congr
    intro p
    dsimp only
    rw [index_]
    simp only [GlobalParityPublicArcNames.slot,decide_eq_true_eq,Nat.add_sub_cancel]
  have bit:=table_read (fun p:PortQuery=>((p.1.d+1)*p.1.d)*p.1.K)
    (fun p=>p.1.bank) (fun p=>names p.1.d p.1.K p.2) ordinal src.first.second.second.second
  exact bit.congr (fun p=>by simp only [bank,Function.comp_apply,Equiv.symm_apply_apply])

end PermissionFile
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.PermissionFile.index_
#print axioms Paper7.PermissionBridgeOrdinary.PermissionFile.port_file
