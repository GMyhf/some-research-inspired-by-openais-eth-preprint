import Paper7.AlgebraPermissionCoreAdaptive
import Paper7.AlgebraCoreOrdinaryPhysical

/-! Keep the inner physical-arc identifications in the same sampled witness
that supplies all the outer cut margins. -/
namespace Paper7.PermissionCoreSample
open Finset CopyCuts CycleCompletion PermissionBundleFrame PermissionPhysicalSecret
  PermissionPureVertices PermissionSecretSurvivors PermissionProbeTranscript PermissionCoreFamily
  PermissionSelectedRepair PermissionRepairedPorts PermissionRetainedModels
open scoped Classical BigOperators

variable {N k K:ℕ} {O:Type} [Nonempty (Fin K)] (root:Fin N) (P:Program (Edge N) K O) (z:Spanning (Fin N))
  (fit:6*k≤N) (σ:Equiv.Perm (Fin N)) (marks:Fin k→PairRounding.Option (Fin K))
  (R:Finset (Fin N)) (a d:R)

theorem sampled_inner (positive:0<K) (large:10000≤N) (small:beta*(avoided (frame P z) z).card≤9*N)
    (size:R.card=N/1000) (ad:a≠d) (pure:∀v∈R,v∉avoided (frame P z) z) (num:k≤N/20) :
    let I:=PermissionRetainedModels.Index P z fit σ marks R
    ∃f:Family (I:=I) P (hist P z) root R a d,(∀(i:I) b,f.pins (.inl (i,b))=pin fit σ marks i.val b) ∧
      ∀e:PermissionCoreSigns.Internal (hist P z).1 R,(f.pins (.inr e)).1=e.val := by
  let s:=frame P z
  let D:=removed s z R
  let I:=PermissionRetainedModels.Index P z fit σ marks R
  obtain ⟨p,exclude,arcs,loc⟩:=ports fit σ marks s z R small (by omega) num
  have many:Fintype.card I≤N/20:=by
    change Fintype.card (selected fit σ marks s D)≤_
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans ((Fintype.card_fin k).le.trans num)
  obtain ⟨T,port,⟨seg⟩,safe,ones⟩:=PermissionArenaRing.ring z (prohibited s z) (compelled s z) p R a d
    large small many size ad pure exclude (signs s z).1 (signs s z).2 arcs
  let marked:I×Bool↪Edge N:=⟨fun t=>(pin fit σ marks t.1.val t.2).1,by
    intro x y eq
    have same:=SixPorts.unique fit σ (a₁:=(x.1.val,x.2)) (a₂:=(y.1.val,y.2)) eq
    exact Prod.ext (Subtype.ext (congrArg (fun t:Fin k×Bool=>t.1) same)) (congrArg (fun t:Fin k×Bool=>t.2) same)⟩
  let copies(t:I×Bool):=(pin fit σ marks t.1.val t.2).2
  have location(t:I×Bool):(marked t).val=(SixSwitch.v T t.1 (PermissionRepairSwitch.tail t.2).castSucc,SixSwitch.v T t.1 (PermissionRepairSwitch.head t.2)):=by
    simpa only [SixSwitch.v,port] using loc t.1 t.2
  obtain ⟨f,pos,internal_⟩:=PermissionCoreFamily.original P z root R a d T seg marked copies
    (fun t=>by rw [port];exact fun h=>exclude t (mem_union_right _ h)) location (by omega) positive pure
    (fun t=>(mem_filter.mp (allowed fit σ marks s D t.1 t.2)).2.1) safe ones
  exact ⟨f,fun i b=>pos (i,b),fun e=>congrArg Prod.fst (internal_ e)⟩

#print axioms sampled_inner
end Paper7.PermissionCoreSample

namespace Paper7.PermissionCoreAdaptive
open Finset CopyCuts CycleCompletion RouteBias HeavyWords TwoPrinted PhysicalCells TwoSchedule PermissionRetainedQuads
  PermissionBundleFrame PermissionProbeTranscript PermissionPhysicalSecret PermissionPureVertices PermissionSecretThreshold
  PermissionSecretSurvivors PermissionRepairedPorts PermissionSelectedRepair PermissionRetainedModels PermissionCoreFamily
open scoped Classical BigOperators

variable {N u v:ℕ} {A:Type} [Fintype A] [DecidableEq A] [Nonempty A] {root:Fin N} {seed:Pins N→Bool}
local instance (n:ℕ) : Nonempty (Fin (printedK n)):=Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies n)

theorem ordinary_inner (many:22≤Fintype.card A) (lg:500000≤Nat.clog 2 N) (large:10000≤N)
    (sched:∀q,q≤17+8*Nat.clog 2 N→TwoSchedule.threshold q≤N/20)
    (P:Program (Edge N) (printedK N) (Layouts u v A root seed))
    (reads:∀x,scale*(domain (inspect P blank x).1).card≤N*(N-1)*printedK N)
    (valid:∀x,PermissionAdaptiveQuads.Valid (inspect P blank x).2) :
    ∃z:Spanning (Fin N),let h:=hist P z
      ∃R:Finset (Fin N),R.card=N/1000 ∧ (∀x∈R,x∉avoided h.1 z) ∧ ∃a d:R,a≠d ∧
      ∃U:Fin (u+1)→Finset A,∃V:Fin (v+1)→Finset (Fin 64),let c:=cut (mainOwner h.2) (appendixOwner h.2) U V
      ∃I:Finset (Fin (N/20)),N/20≤2*I.card ∧ ∃f:Family (I:=I) P h root R a d,(∀e:PermissionCoreSigns.Internal h.1 R,(f.pins (.inr e)).1=e.val) ∧ ∃orient:I→Bool,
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
  obtain ⟨f,pins,ends⟩:=PermissionCoreSample.sampled_inner root P z fit σ marks R a d (PrintedWidths.positive_copies _) large small size ad pure (le_refl _)
  refine ⟨z,R,size,pure,a,d,ad,U,V,I,nI,f,ends,fun i=>(marks i.val).2,fun q=>⟨?_,(high q).2⟩⟩
  simp only [pins]
  exact (high q).1.trans_eq (congrArg abs (PermissionAdaptiveWitness.score c s D fit σ marks q))

#print axioms ordinary_inner
end Paper7.PermissionCoreAdaptive
