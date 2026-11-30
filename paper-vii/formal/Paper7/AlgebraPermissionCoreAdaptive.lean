import Paper7.AlgebraPermissionCoreSample
import Paper7.AlgebraPermissionAdaptiveWitness
import Paper7.AlgebraPermissionCoreTrailer

/-! The pure arena and its two endpoints are fixed once on one actual
returned layout, independently of all subsequently supplied core graphs. -/
namespace Paper7.PermissionCoreAdaptive
open Finset CopyCuts CycleCompletion RouteBias HeavyWords TwoPrinted PhysicalCells TwoSchedule PermissionRetainedQuads
  PermissionBundleFrame PermissionProbeTranscript PermissionPhysicalSecret PermissionPureVertices PermissionSecretThreshold
  PermissionSecretSurvivors PermissionRepairedPorts PermissionSelectedRepair PermissionRetainedModels PermissionCoreFamily
open scoped Classical BigOperators

variable {N u v:ℕ} {A:Type} [Fintype A] [DecidableEq A] [Nonempty A] {root:Fin N} {seed:Pins N→Bool}
local instance (n:ℕ) : Nonempty (Fin (printedK n)):=Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies n)

theorem ordinary (many:22≤Fintype.card A) (lg:500000≤Nat.clog 2 N) (large:10000≤N)
    (sched:∀q,q≤17+8*Nat.clog 2 N→TwoSchedule.threshold q≤N/20)
    (P:Program (Edge N) (printedK N) (Layouts u v A root seed))
    (reads:∀x,scale*(domain (inspect P blank x).1).card≤N*(N-1)*printedK N)
    (valid:∀x,PermissionAdaptiveQuads.Valid (inspect P blank x).2) :
    ∃z:Spanning (Fin N),let h:=hist P z
      ∃R:Finset (Fin N),R.card=N/1000 ∧ (∀x∈R,x∉avoided h.1 z) ∧ ∃a d:R,a≠d ∧
      ∃U:Fin (u+1)→Finset A,∃V:Fin (v+1)→Finset (Fin 64),let c:=cut (mainOwner h.2) (appendixOwner h.2) U V
      ∃I:Finset (Fin (N/20)),N/20≤2*I.card ∧ ∃f:Family (I:=I) P h root R a d,∃orient:I→Bool,
        ∀q:Coordinates u v,(TwoSchedule.margin (N/20) (width q):ℚ)≤|BangCore.dot (AnalysisSplit.vec
          (fun j i=>c j (f.pins (.inl (i,false)))) (fun j i=>c j (f.pins (.inl (i,true)))) q) (BangCore.bitSign ∘ orient)| ∧
          N≤102400000*TwoSchedule.margin (N/20) (width q)*(width q).sqrt := by
  obtain ⟨z,small,_,quad⟩:=PermissionAdaptiveQuads.ordinary many lg (by omega) sched P reads valid
  let s:=frame P z
  obtain ⟨R,size,pure,A₀,inA,D₀,inD,distinct⟩:=PermissionCoreTrailer.arena s z large small
  let a:R:=⟨A₀,inA⟩;let d:R:=⟨D₀,inD⟩
  have ad:a≠d:=fun eq=>distinct (congrArg Subtype.val eq)
  obtain ⟨U,V,σ,marks,nI,high⟩:=quad R (by omega)
  let fit:6*(N/20)≤N:=by omega
  let D:=removed s z R
  let I:=selected fit σ marks s D
  let h:=hist P z
  let c:=cut (mainOwner h.2) (appendixOwner h.2) U V
  obtain ⟨f,pins⟩:=PermissionCoreSample.sampled root P z fit σ marks R a d (PrintedWidths.positive_copies _) large small size ad pure (le_refl _)
  refine ⟨z,R,size,pure,a,d,ad,U,V,I,nI,f,fun i=>(marks i.val).2,fun q=>⟨?_,(high q).2⟩⟩
  simp only [pins]
  exact (high q).1.trans_eq (congrArg abs (PermissionAdaptiveWitness.score c s D fit σ marks q))

#print axioms ordinary
end Paper7.PermissionCoreAdaptive
