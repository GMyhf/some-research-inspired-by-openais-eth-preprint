import Paper7.AlgebraBridgeOrdinaryCorePhysical
import Paper7.AlgebraPermissionBridgePlantedClock
import Paper7.AlgebraPermissionPlantedPhysical

/-! One graph-only query on at most the number of vertices of the supplied
bounded-degree graph, on precisely the chosen planted assignments of the
actual physical adaptive CNF cube, for every outer assignment. -/
namespace Paper7.PermissionBridgeOrdinary.CorePlan.Planted
open Finset CopyCuts CycleCompletion PermissionProbeTranscript PermissionPhysicalSecret PermissionCoreFamily PermissionCorePhysical
  PermissionBundleFrame PermissionCoreSigns PermissionSecretTour PermissionPureVertices PermissionSecretSurvivors PermissionRepairVertices
  PermissionPlantedOrder PermissionBridgePlantedClock PermissionBridgeTerminal PermissionBridgeOracleTerminal PermissionBridgeQuery
open scoped Classical BigOperators

variable {N K:ℕ} {O I X:Type} [Fintype I] [Fintype X] [DecidableEq X]
  (P:Program (Edge N) K O) (z:Spanning (Fin N)) (root:Fin N) (R:Finset (Fin N)) (a d:R)
  (F:Family (I:=I) P (hist P z) root R a d) (J:Finset (Arc X)) (s t:X)

theorem input (large:10000≤N) (size:R.card=N/1000) (ad:a≠d) (pure:∀v∈R,v∉avoided (hist P z).1 z)
    (st:s≠t) (degr:∀x,degree J x≤3) (n:Fintype.card X≤N/4000):
    ∃b:Internal (hist P z).1 R→Bool,∀sig:I→Bool→Bool,
      countCNF root (F.input sig b)=count (banned J) s t*∏i,((sig i false).toNat+(sig i true).toNat) ∧
      ∃C,(Source.ofGraph (originalGraph (F.input sig b)) root (N/4000)).prepared=some C ∧
        arity C≤N/4000 ∧ answer C value=countCNF root (F.input sig b):=by
  obtain ⟨b,number,f,h,y,e,first,finish,coreEq,graph⟩:=PermissionPlantedPhysical.presented
    (hist P z).1 z large R a d ad size pure J s t degr n
  obtain ⟨p,close⟩:=TourMarginals.exists_arc (Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨s,t,st⟩⟩) t s st.symm
  let ord:=transported p s t h y close e
  let bad:=univ.map f
  have range_(i:Node X (PermissionPlantedLabels.U R a d f)):
      (e i).val∈bad ↔ ∃x,i=core x:=by
    constructor
    · intro inside;obtain ⟨v,_,eq⟩:=mem_map.mp inside
      exact ⟨v,e.injective (Subtype.ext (eq.symm.trans (coreEq v).symm))⟩
    · rintro ⟨v,rfl⟩;exact mem_map.mpr ⟨v,mem_univ v,(coreEq v).symm⟩
  have cl:ord.val d=a:=(congrArg ord.val finish.symm).trans ((step p s t h y close e exit).trans first)
  have position_(i:Node X (PermissionPlantedLabels.U R a d f)):
      HamiltonianClock.position ord.val a ord.property (e i)=clock p s h y i:=by
    exact (congrArg (fun x:R=>HamiltonianClock.position ord.val x ord.property (e i)) first.symm).trans (time p s t h y close e i)
  have sub:bad⊆R:=by intro v hv;obtain ⟨x,_,eq⟩:=mem_map.mp hv;exact eq ▸ coreEq x ▸ (e (core x)).property
  have local_(x v:R)(on:induced (hist P z).1 R b x v):
      (x.val∈bad ∧ v.val∈bad) ∨ (x≠d ∧ v=ord.val x):=by
    obtain ⟨i,rfl⟩:=e.surjective x;obtain ⟨j,rfl⟩:=e.surjective v
    rcases edge_form p s t h y (banned J) i j ((graph i j).mp on) with core_|⟨ne,eq⟩
    · exact Or.inl ⟨(range_ i).mpr core_.1,(range_ j).mpr core_.2⟩
    · exact Or.inr ⟨fun same=>ne (e.injective (same.trans finish.symm)),(congrArg e eq).trans (step p s t h y close e i).symm⟩
  refine ⟨b,fun sig=>⟨by rw [F.models,number],?_⟩⟩
  have nx:0<Fintype.card X:=Fintype.card_pos_iff.mpr ⟨s⟩
  apply CorePlan.Physical.restricted F sig b (by omega) ord cl bad sub (by exact ⟨f s,mem_map.mpr ⟨s,mem_univ _,rfl⟩⟩)
      1 (Fintype.card X) nx (by omega) _ local_ (N/4000) (by simpa only [bad,card_map,card_univ] using n)
  intro x;obtain ⟨i,rfl⟩:=e.surjective x
  rw [position_];exact (range_ i).trans (window p s h y i)

#print axioms input
end Paper7.PermissionBridgeOrdinary.CorePlan.Planted
