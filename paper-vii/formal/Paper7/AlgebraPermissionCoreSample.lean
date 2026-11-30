import Paper7.AlgebraPermissionCoreFamily
import Paper7.AlgebraPermissionRetainedModels

/-! Realize every retained sample on the arena-preserving physical
subcube with the same ordered copies as the original margin witness. -/
namespace Paper7.PermissionCoreSample
open Finset CopyCuts CycleCompletion PermissionBundleFrame PermissionPhysicalSecret
  PermissionPureVertices PermissionSecretSurvivors PermissionProbeTranscript PermissionCoreFamily
  PermissionSelectedRepair PermissionRepairedPorts PermissionRetainedModels
open scoped Classical BigOperators

variable {N k K:ℕ} {O:Type} [Nonempty (Fin K)] (root:Fin N) (P:Program (Edge N) K O) (z:Spanning (Fin N))
  (fit:6*k≤N) (σ:Equiv.Perm (Fin N)) (marks:Fin k→PairRounding.Option (Fin K))
  (R:Finset (Fin N)) (a d:R)

theorem sampled (positive:0<K) (large:10000≤N) (small:beta*(avoided (frame P z) z).card≤9*N)
    (size:R.card=N/1000) (ad:a≠d) (pure:∀v∈R,v∉avoided (frame P z) z) (num:k≤N/20) :
    let I:=PermissionRetainedModels.Index P z fit σ marks R
    ∃f:Family (I:=I) P (hist P z) root R a d,∀(i:I) b,f.pins (.inl (i,b))=pin fit σ marks i.val b := by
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
  obtain ⟨f,pos,_⟩:=PermissionCoreFamily.original P z root R a d T seg marked copies
    (fun t=>by rw [port];exact fun h=>exclude t (mem_union_right _ h)) location (by omega) positive pure
    (fun t=>(mem_filter.mp (allowed fit σ marks s D t.1 t.2)).2.1) safe ones
  exact ⟨f,fun i b=>pos (i,b)⟩

#print axioms sampled
end Paper7.PermissionCoreSample
