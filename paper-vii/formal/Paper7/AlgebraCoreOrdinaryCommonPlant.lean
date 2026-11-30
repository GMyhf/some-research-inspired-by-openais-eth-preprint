import Paper7.AlgebraCoreOrdinaryCommonPins

/-! The ordinary encoder is fixed before the adaptive branch. The same
realizable transcript, arena, outer signs and cut margins support every
subsequently supplied directed degree-three core. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary.Common
open Finset CopyCuts CycleCompletion RouteBias HeavyWords TwoPrinted PhysicalCells TwoSchedule
open PermissionSecretTour PermissionRetainedQuads PermissionBundleFrame PermissionProbeTranscript PermissionPhysicalSecret
open PermissionPureVertices PermissionSecretThreshold PermissionSecretSurvivors PermissionRepairedPorts
open PermissionSelectedRepair PermissionRetainedModels PermissionCoreFamily
open NativeDfsControl NativeDfsControl.Files
open scoped Classical BigOperators
set_option maxHeartbeats 850000
attribute [local irreducible] Computes

variable {D u v:ℕ} {A:Type} [Fintype A] [DecidableEq A] [Nonempty A]
local instance (n:ℕ) : Nonempty (Fin (printedK n)):=Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies n)
variable {root:Fin (D+1)} {seed:Pins (D+1)→Bool}

/-- The job reads the original ordered graph and its two endpoints,
plus the fixed-size arena file, baseline and copy mask. -/
def Encodes {I:Type} [Fintype I] (P:Program (Edge (D+1)) (printedK (D+1)) (Layouts u v A root seed))
    (z:Spanning (Fin (D+1))) (R:Finset (Fin (D+1))) (a d:R) (large:10000≤(D+1))
    (f:Family (I:=I) P (hist P z) root R a d):Prop:=
  ∀(size:R.card=(D+1)/1000) (pure:∀x∈R,x∉avoided (hist P z).1 z) (different:a≠d)
    (m:ℕ) (J:Finset (Arc (Fin m))) (s t:Fin m) (st:s≠t) (deg:∀x,PermissionPureVertices.degree J x≤3) (room:m≤(D+1)/4000)
    (sig:I→Bool→Bool),
    let arena:Arena:=⟨D,printedK (D+1),(hist P z).1,z,R,a,d,different,large,size,pure⟩
    let core:CoreInput:=⟨arena,m,J,s,t,st,deg,room⟩
    let job:=PhysicalJob.family (I:=I) core P (hist P z).2 root f sig
    CopyCuts.countCNF root job.result.signs=PermissionCorePhysical.count (PermissionRepairVertices.banned J) s t *
      ∏i,((sig i false).toNat+(sig i true).toNat) ∧ inspect P blank job.result.signs=hist P z

theorem original (many:22≤Fintype.card A) (lg:500000≤Nat.clog 2 (D+1)) (large:10000≤(D+1))
    (sched:∀q,q≤17+8*Nat.clog 2 (D+1)→TwoSchedule.threshold q≤(D+1)/20)
    (P:Program (Edge (D+1)) (printedK (D+1)) (Layouts u v A root seed))
    (reads:∀x,scale*(domain (inspect P blank x).1).card≤(D+1)*((D+1)-1)*printedK (D+1))
    (valid:∀x,PermissionAdaptiveQuads.Valid (inspect P blank x).2) :
    Computes PhysicalJob.raw (fun j=>j.result.raw) ∧
    ∃z:Spanning (Fin (D+1)),let h:=hist P z
      ∃R:Finset (Fin (D+1)),R.card=(D+1)/1000 ∧ (∀x∈R,x∉avoided h.1 z) ∧ ∃a d:R,a≠d ∧
      ∃U:Fin (u+1)→Finset A,∃V:Fin (v+1)→Finset (Fin 64),let c:=cut (mainOwner h.2) (appendixOwner h.2) U V
      ∃I:Finset (Fin ((D+1)/20)),(D+1)/20≤2*I.card ∧ ∃f:Family (I:=I) P h root R a d,
      Encodes (I:=↥I) P z R a d large f ∧ ∃orient:I→Bool,
        ∀q:Coordinates u v,(TwoSchedule.margin ((D+1)/20) (width q):ℚ)≤|BangCore.dot (AnalysisSplit.vec
          (fun j i=>c j (f.pins (.inl (i,false)))) (fun j i=>c j (f.pins (.inl (i,true)))) q) (BangCore.bitSign ∘ orient)| ∧
          (D+1)≤102400000*TwoSchedule.margin ((D+1)/20) (width q)*(width q).sqrt :=by
  obtain ⟨z,R,sz,pure,a,d,ad,U,V,I,num,f,ends,orient,margin⟩:=
    PermissionCoreAdaptive.ordinary_inner many lg large sched P reads valid
  refine ⟨PhysicalJob.original,z,R,sz,pure,a,d,ad,U,V,I,num,f,?_,orient,margin⟩
  intro rs safe ne m J s t st deg room sig
  let arena:Arena:=⟨D,printedK (D+1),(hist P z).1,z,R,a,d,ne,large,rs,safe⟩
  let core:CoreInput:=⟨arena,m,J,s,t,st,deg,room⟩
  exact ⟨PhysicalJob.counted core P _ root f ends sig,PhysicalJob.transcript core P _ root f ends sig⟩

end Paper7.PermissionCoreOrdinary.Common
#print axioms Paper7.PermissionCoreOrdinary.Common.original
