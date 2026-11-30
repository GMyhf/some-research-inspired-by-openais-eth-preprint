import Paper7.AlgebraPermissionCoreCoordinates
import Paper7.AlgebraPermissionArenaRing

/-! One genuine Boolean subcube of original permission signs with all
outer switches and every unread internal arc free simultaneously. -/
namespace Paper7.PermissionCoreFamily

open Finset CopyCuts CycleCompletion PermissionBundleFrame PermissionProbeTranscript PermissionPhysicalSecret
  PermissionPureVertices PermissionSecretSurvivors PermissionMarkedCube PermissionCoreCoordinates
  PermissionCoreSigns PermissionCorePhysical PermissionCoreSegment SixSwitch
open scoped Classical BigOperators

structure Family {N K:ℕ} {I O:Type} [Fintype I] (P:Program (Edge N) K O) (hist:Frame (Edge N) K×O)
    (root:Fin N) (R:Finset (Fin N)) (a d:R) where
  pins:PermissionCoreCoordinates.Index (I:=I) hist.1 R↪Port N K
  input:(I→Bool→Bool)→(Internal hist.1 R→Bool)→Port N K→Bool
  layout:Blocks I (Fin N)
  segment:Segment (⟨layout.tour,layout.spanning⟩:Spanning (Fin N)) R a d
  off:∀t,layout.port t∉R
  exposed:∀sig h (e:Edge N),(∀j,input sig h (e,j)=true) ↔
    PermissionCorePhysical.raw layout (induced hist.1 R h) sig d e.val.1 e.val.2
  outer:∀sig h i, input sig h (pins (.inl i))=sig i.1 i.2
  core:∀sig h e,input sig h (pins (.inr e))=h e
  frozen:∀sig h sig' h' p,(∀i,pins i≠p)→input sig h p=input sig' h' p
  branch:∀sig h,inspect P blank (input sig h)=hist
  models:∀sig h,countCNF root (input sig h)=count (induced hist.1 R h) a d*∏i,((sig i false).toNat+(sig i true).toNat)

variable {N K:ℕ} {I O:Type} [Fintype I] [DecidableEq I] [Nonempty (Fin K)]
  (P:Program (Edge N) K O) (z:Spanning (Fin N)) (root:Fin N)
  (R:Finset (Fin N)) (a d:R) (T:Blocks I (Fin N)) (base:Segment (⟨T.tour,T.spanning⟩:Spanning (Fin N)) R a d)
  (outer:I×Bool↪Edge N) (copy:I×Bool→Fin K) (far:∀t,T.port t∉R)
  (loc:∀t,(outer t).val=(v T t.1 (PermissionRepairSwitch.tail t.2).castSucc,v T t.1 (PermissionRepairSwitch.head t.2)))

noncomputable abbrev hist:=online P blank (law (physical N) z)

include base far loc in
theorem original (large:2≤N) (positive:0<K)
    (pure:∀v∈R,v∉avoided (hist P z).1 z)
    (unused:∀i,(hist P z).1 (outer i,copy i)=none)
    (safe:∀u y,¬internal R d u → PermissionRepairSwitch.edge T u y → ¬PermissionRepairVertices.banned (prohibited (hist P z).1 z) u y)
    (ones:∀e∈compelled (hist P z).1 z,∀sig:I→Bool→Bool,PermissionRepairSwitch.enabled T sig e.val.1 e.val.2) :
    ∃f:Family (I:=I) P (hist P z) root R a d,
      (∀i,f.pins (.inl i)=(outer i,copy i)) ∧
      ∀e:Internal (hist P z).1 R,f.pins (.inr e)=(e.val,unread (hist P z).1 e.val e.property.2.2) := by
  let s:=(hist P z).1
  let arc:=PermissionCoreCoordinates.arcs s R T outer far loc
  let owner:=PermissionCoreCoordinates.owner (I:=I) s R copy
  let pin:=PermissionCoreCoordinates.pin s R T outer copy far loc
  let target:=PermissionCoreCoordinates.target s R T d
  let X(sig:I→Bool→Bool)(h:Internal s R→Bool):=fill s (rep s arc owner) (target sig h)
  have raw (sig:I→Bool→Bool) (h:Internal s R→Bool):=PermissionMarkedCube.program arc owner P (law (physical N) z)
    positive (unread_ s R T outer copy far loc unused) (target sig h)
    (PermissionCoreSigns.fixed s z R T d pure sig h safe (fun e he=>ones e he sig))
  let f:Family (I:=I) P (hist P z) root R a d:=
    {pins:=pin,input:=X,layout:=T,segment:=base,off:=far,
     exposed:=fun sig h e=>((raw sig h).2.1 e).trans (by simp only [target,PermissionCoreCoordinates.target,decide_eq_true_eq];rfl)
     outer:=fun sig h i=>((raw sig h).2.2 (.inl i)).trans (PermissionCoreCoordinates.outer_bit s R T outer far loc d sig h i.1 i.2)
     core:=fun sig h e=>((raw sig h).2.2 (.inr e)).trans (inner_bit s R T d sig h e)
     frozen:=fun sig h sig' h' p no=>PermissionRepairedInputs.elsewhere s arc owner _ _
       (PermissionCoreCoordinates.rest s R T outer far loc d sig sig' h h') p no
     branch:=fun sig h=>(raw sig h).1
     models:=fun sig h=>PermissionCorePhysical.original T base far (induced s R h) sig root (X sig h) large
       (fun e=>((raw sig h).2.1 e).trans (by simp only [target,PermissionCoreCoordinates.target,decide_eq_true_eq]))}
  exact ⟨f,fun _=>rfl,fun _=>rfl⟩

#print axioms original
end Paper7.PermissionCoreFamily
