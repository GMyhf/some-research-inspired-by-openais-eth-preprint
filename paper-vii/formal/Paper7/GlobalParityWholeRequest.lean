import Paper7.GlobalParitySignedBinary
import Paper7.GlobalParityHostBounds
import Paper7.GlobalParityReflectedQuery
import Paper7.GlobalParityQueryInputs

/-! The returned ordinary file names the same dense reflected host whose
positive child's lowest bit is counted. Both ordinary transductions
start on the original source or on its actual intermediate output. -/
noncomputable section
namespace Paper7.GlobalParityWholeRequest
open DefinitionalCNF PermissionRightDeclaredFile PermissionRightDeclaredFile.Instance PermissionFixedPhysicalMap
open GlobalParitySignDimensions GlobalParitySignedModels GlobalParityOrderedModels
open GlobalParityBareSigns GlobalParityPermissionOffsets OrdinaryPermissions HCPermissions PermanentEncoding HCSwitch
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized Counter ReductionLanguages
open PermissionExposedDoubleWire GlobalParityOriginalPermissionFile
open scoped Classical
def Answers (x:Input) (count:ℕ):Prop:=∃(n:ℕ) (F:CNF (Fin n)) (sm:∀v,Fintype.card (CNFCloning.Fiber F v)≤3)
    (th:∀c∈F,c.length≤3),Fields.bits x=wire (GlobalParityReflectedQuery.request F sm th) ∧
    ∀(pol:ExposureSeats.Units (GlobalParityReflectedQuery.geo F sm th).slot→Bool) (depth p H dt:ℕ),
      (GlobalParityNativeAddress.word (GlobalParityReflectedQuery.G F) (GlobalParityReflectedQuery.geo F sm th) pol depth
        (PermissionExposedRun.precision (GlobalParityReflectedQuery.G F) p H dt-1)).val%2=count%2
def HostWrites (f:Input→Input):Prop:=∀d:ℕ,∀x:Input,x.1=length_ (d+1)→∀s:P (K:=copies (d+1)) (loopless (d+1))→Bool,
    (∀i,ram x (offset i)=s i)→f x=Fields.word (PermissionIndexedFile.write (GlobalParityCompleteHost.form d (w d) (copies (d+1)) s))
def LayoutWrites (f:Input→Input):Prop:=∀(q:ℕ) (F:CNF (Fin q)) (sm:∀v,Fintype.card (CNFCloning.Fiber F v)≤3)
    (th:∀c∈F,c.length≤3), q≤(PermissionIndexedFile.write F).length→
      Fields.bits (f (Fields.word (PermissionIndexedFile.write F)))=wire (GlobalParityReflectedQuery.request F sm th)
theorem answered {n:ℕ} (F:CNF (Fin n)) (ready:GlobalParityHostBounds.Ready F) (g:Input→Input) (last:LayoutWrites g):
    Answers (g (Fields.word (PermissionIndexedFile.write F))) (Nat.card (model F)):=by
  obtain ⟨sm,th,used,charge_⟩:=ready
  exact ⟨n,F,sm,th,last n F sm th charge_,fun pol depth p H dt=>GlobalParityReflectedQuery.lowest F sm th used pol depth p H dt⟩
theorem receives (f g:Input→Input) (first:HostWrites f) (last:LayoutWrites g) (D K:ℕ) (r:Fin D) (rz:r.val=0)
    (neg:Edge (loopless D)→Bool) (pos:Edge (loopless D)→Fin K→Bool) (x:Input) (len:x.1=length_ D) (copies_:K=copies D)
    (live:∀i,ram x (offset i)=bits neg pos i) (count:ℕ) (models_:Nat.card (model (immutable (loopless D) r (bits neg pos)))=count):
    Answers (g (f x)) count:=by
  cases D with
  | zero=>exact Fin.elim0 r
  | succ d=>
    have R:r=0:=Fin.ext rz;subst r;subst K
    let c:=copies (d+1);let s:=bits neg pos
    rw [first d x len s live]
    have count_:= (Nat.card_congr (models d c neg pos)).trans models_
    rw [←count_]
    exact answered (GlobalParityCompleteHost.form d (w d) c s) (GlobalParityHostBounds.formed d c s) g last
theorem original:∃output:Instance→Input,Computed explicitSource output ∧
    Computed (fun j:{I:Instance//I.Bounded}=>j.val.source) (fun j=>output j.val) ∧ ∀I,Answers (output I) (Nat.card {x//Holds I.f x}):=by
  obtain ⟨M,o,f,A,a,m,hf⟩:=GlobalParitySignedBinary.ordinary
  obtain ⟨N,v,g,B,b,n,hg⟩:=GlobalParityReflectedQuery.ordinary
  let result:=fun I:Instance=>g (f (physical I))
  have setup {T:Type} (h:T→Instance):Computed (fun i=>physical (h i)) (fun i=>result (h i)):=
    compose (from_total _ (fun i=>f (physical (h i))) M o f A a m (fun _=>rfl))
      (from_total _ _ N v g B b n (fun _=>rfl))
  refine ⟨result,compose GlobalParityOriginalPermissionFile.physical_map.1 (setup id),compose GlobalParityOriginalPermissionFile.physical_map.2 (setup Subtype.val),?_⟩
  intro I
  exact receives f g hf hg (D I) (K I) (root I) rfl (fun _=>true)
    (fun e j=>if j=copy I then GlobalParityHamiltonianPermission.gate (GlobalParityPaddedCount.result (edges I)) e else true) (physical I)
    (GlobalParityQueryInputs.length_source I) (GlobalParityQueryInputs.measured I) (GlobalParityQueryInputs.cell I) _ (GlobalParityOriginalPermissionFile.counted I)
#print axioms original
end Paper7.GlobalParityWholeRequest
end
