import Paper7.GlobalLayoutCNFPorts
import Paper7.GlobalLayoutClass
import Paper7.GlobalParityWholeRequest

/-! The uniform chosen-layout calculation starts at the original physical
permission signs. The same machine infers the host dimension and prints
the chronological, signed, three-incidence Hamiltonian formula. Every
original verifier request is represented on this very source. -/
noncomputable section
namespace Paper7.GlobalLayout.SignedSource
open DefinitionalCNF GlobalParitySignedModels GlobalParitySignDimensions GlobalParityBareSigns
open GlobalParityPermissionOffsets HCPermissions OrdinaryPermissions PermanentEncoding HCSwitch
open NativeDfsControl NativeDfsControl.Files NativeValueOracle CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open PermissionRightDeclaredFile GlobalParityOriginalPermissionFile
attribute [local irreducible] Prints Computes

structure Job where
  d:ℕ
  x:Input
  length_:x.1=GlobalParitySignDimensions.length_ (d+1)
  neg:Edge (loopless (d+1))→Bool
  pos:Edge (loopless (d+1))→Fin (copies (d+1))→Bool
  signs:∀i,ram x (offset i)=bits neg pos i

def source (j:Job):=Fields.bits j.x
abbrev F (j:Job):=whole j.d (copies (j.d+1)) j.neg j.pos
theorem ready (j:Job):GlobalParityHostBounds.Ready (F j):=GlobalParityHostBounds.formed _ _ _
attribute [local irreducible] GlobalParityCompleteHost.form GlobalParityCompleteHost.encoded GlobalParitySignedHost.raw
def toForm {n:ℕ} (φ:CNF (Fin n)) (ok:GlobalParityHostBounds.Ready φ):CNFPorts.Form:=⟨⟨n,φ,ok.2.1⟩,ok.2.2.2⟩
def ordinary (j:Job):CNFPorts.Form:=toForm _ (ready j)
theorem prepare:Prints source (CNFPorts.source∘SignedSource.ordinary):=by
  obtain ⟨D,o,f,C,e,cost,paper⟩:=GlobalParitySignedBinary.ordinary
  unfold Prints
  refine ⟨D,o,f,C,e,cost,fun j=>?_⟩
  change f (Fields.word (Fields.bits j.x))=_;rw [Fields.word_bits]
  exact paper j.d j.x j.length_ (bits j.neg j.pos) j.signs

def count_ (j:Job):=Nat.card (model (F j))
theorem same (j:Job):count_ j=Nat.card (model (immutable (loopless (j.d+1)) 0 (bits j.neg j.pos))):=
  Nat.card_congr (models j.d (copies (j.d+1)) j.neg j.pos)

theorem represents (D K:ℕ) (r:Fin D) (rz:r.val=0) (neg:Edge (loopless D)→Bool) (pos:Edge (loopless D)→Fin K→Bool)
    (x:Input) (len:x.1=GlobalParitySignDimensions.length_ D) (kk:K=copies D)
    (live:∀i,ram x (offset i)=bits neg pos i) (z:ℕ) (equal:Nat.card (model (immutable (loopless D) r (bits neg pos)))=z):
    ∃j:Job,j.x=x ∧ count_ j=z:=by
  cases D with
  | zero=>exact Fin.elim0 r
  | succ d=>
    have rr:r=0:=Fin.ext rz;subst r;subst K
    let j:Job:=⟨d,x,len,neg,pos,live⟩
    exact ⟨j,rfl,(same j).trans equal⟩

theorem embedded (I:Instance):∃j:Job,j.x=physical I ∧ count_ j=Class.models I:=
  represents (D I) (K I) (root I) rfl (fun _=>true)
    (fun e j=>if j=copy I then GlobalParityHamiltonianPermission.gate (GlobalParityPaddedCount.result (edges I)) e else true) (physical I)
    (GlobalParityQueryInputs.length_source I) (GlobalParityQueryInputs.measured I) (GlobalParityQueryInputs.cell I) _ (GlobalParityOriginalPermissionFile.counted I)

theorem lower (solver:Prints source (fun j=>Fields.natField (count_ j))):CountsInFP:=by
  let sel:=fun I:Instance=>Classical.choose (embedded I)
  have spec (I:Instance):(sel I).x=physical I ∧ count_ (sel I)=Class.models I:=Classical.choose_spec (embedded I)
  apply Class.uniform
  have s:Prints Class.source (source∘sel):=(copy Class.source).congr (fun I=>congrArg Fields.bits (spec I).1.symm)
  exact (s.then_ (solver.reindex sel)).congr (fun I=>congrArg Fields.natField (spec I).2)
end Paper7.GlobalLayout.SignedSource
#print axioms Paper7.GlobalLayout.SignedSource.prepare
#print axioms Paper7.GlobalLayout.SignedSource.same
#print axioms Paper7.GlobalLayout.SignedSource.lower
