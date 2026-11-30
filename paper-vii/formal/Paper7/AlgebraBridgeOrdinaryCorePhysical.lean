import Paper7.AlgebraPermissionBridgeHiddenRing
import Paper7.AlgebraPermissionCoreFamily
import Paper7.AlgebraBridgeOrdinaryCoreHiddenRing

/-! The bounded-query algorithm sees precisely the graph decoded from a
real member of the original adaptive CNF cube, for any filled internal
permissions and every assignment to the retained outer pins. -/
namespace Paper7.PermissionBridgeOrdinary.CorePlan.Physical
open Finset CopyCuts CycleCompletion HamiltonianClock PermissionBundleFrame PermissionProbeTranscript PermissionCoreSegment
  PermissionCoreFamily PermissionCoreSigns PermissionCorePhysical PermissionBridgeTerminal PermissionBridgeQuery
  PermissionBridgeOracleTerminal PermissionBridgeCycles
open scoped Classical

variable {N K:ℕ} {I O:Type} [Fintype I] {P:Program (Edge N) K O} {hist:PermissionBundleFrame.Frame (Edge N) K×O}
    {r:Fin N} {R:Finset (Fin N)} {a d:R} (F:Family (I:=I) P hist r R a d)
    (sig:I→Bool→Bool) (b:Internal hist.1 R→Bool)

theorem actual (x y:Fin N)(ne:x≠y):originalGraph (F.input sig b) x y=true ↔
    raw F.layout (induced hist.1 R b) sig d x y:=by
  let e:Edge N:=⟨(x,y),decide_eq_true ne⟩
  simpa only [originalGraph,dif_pos ne,decide_eq_true_eq] using F.exposed sig b e

theorem physical (large:2≤N)(k:ℕ) (C:PermissionBridgeQuery.Plan)
    (accepted:(Source.ofGraph (originalGraph (F.input sig b)) r k).prepared=some C):
    arity C≤k ∧ answer C value=countCNF r (F.input sig b):=by
  have budget:=((Source.ofGraph (originalGraph (F.input sig b)) r k).prepared_bound C accepted).1
  have correct:=(Source.ofGraph (originalGraph (F.input sig b)) r k).prepared_sound C accepted
  refine ⟨budget,correct.trans (PermissionCoreModels.count r (F.input sig b) (fun x y=>originalGraph (F.input sig b) x y=true) large ?_).symm⟩
  intro e;have ne:e.val.1≠e.val.2:=of_decide_eq_true e.property
  simp only [originalGraph,dif_pos ne,decide_eq_true_eq]

theorem external (x y:Fin N)(edge:PermissionRepairSwitch.enabled F.layout sig x y):
    (∃i j k,x=F.layout.port (i,j) ∧ y=F.layout.port (i,k)) ∨ y=F.layout.tour x:=by
  by_cases out:SixSwitch.Other F.layout x
  · exact Or.inr (edge.1.2 out)
  · simp only [SixSwitch.Other,not_forall,not_not] at out
    obtain ⟨i,j,eq⟩:=out
    rcases edge.1.1 i j eq with dest|dest
    · exact Or.inl ⟨i,j.castSucc,PermissionRepairSwitch.dest j false,eq,dest⟩
    · exact Or.inl ⟨i,j.castSucc,PermissionRepairSwitch.dest j true,eq,dest⟩

theorem restricted (large:2≤N)(ord:Spanning R)(close:ord.val d=a)
    (bad:Finset (Fin N))(sub:bad⊆R)(any:bad.Nonempty)(lo hi:ℕ)(lh:lo≤hi)(cap:hi<R.card)
    (interval:∀x:R,x.val∈bad ↔ lo≤position ord.val a ord.property x ∧ position ord.val a ord.property x≤hi)
    (local_:∀x y:R,induced hist.1 R b x y→(x.val∈bad ∧ y.val∈bad) ∨ (x≠d ∧ y=ord.val x))
    (limit:ℕ)(budget:bad.card≤limit):
    ∃C,(Source.ofGraph (originalGraph (F.input sig b)) r limit).prepared=some C ∧ arity C≤limit ∧ answer C value=countCNF r (F.input sig b):=by
  let T:=F.layout
  let H(_:R)(_:R):Prop:=True
  let path:Path H a d:=⟨ord,close,fun _ _=>trivial⟩
  let f:=insertPath F.segment H path
  let seg:Segment f R a d:=⟨ord,close,inner F.segment H path,F.segment.proper⟩
  have clock(x:R):position f.val a.val f.property x.val=position ord.val a ord.property x:=PermissionBridgeCoreClock.inside seg x
  have window(x:Fin N):x∈bad ↔ lo≤position f.val a.val f.property x ∧ position f.val a.val f.property x≤hi:=by
    by_cases hx:x∈R
    · let i:R:=⟨x,hx⟩
      change i.val∈bad ↔ lo≤position f.val a.val f.property i.val ∧ position f.val a.val f.property i.val≤hi
      rw [clock];exact interval i
    · have out:R.card≤position f.val a.val f.property x:=Nat.le_of_not_gt (fun eq=>hx ((PermissionBridgeCoreClock.member seg x).mpr eq))
      exact iff_of_false (fun v=>hx (sub v)) (fun v=>by omega)
  have step(x:Fin N)(o:¬internal R d x):f.val x=T.tour x:=outer F.segment H path x o
  have spine(i:I)(j:Fin 5):f.val (T.port (i,j.castSucc))=T.port (i,j.succ):=
    (step _ (fun e=>F.off _ e.1)).trans (T.next_in i j)
  let G:=originalGraph (F.input sig b)
  have edge(x y:Fin N)(arc:G x y=true):
      (x∈bad ∧ y∈bad) ∨ (∃i j k,x=T.port (i,j) ∧ y=T.port (i,k)) ∨ y=f.val x:=by
    have ne:x≠y:=by intro eq;subst y;simp [G,originalGraph] at arc
    have on:raw T (induced hist.1 R b) sig d x y:=(actual F sig b x y ne).mp arc
    by_cases hx:x∈R
    · by_cases hy:y∈R
      · have bits:= (dif_pos hy).mp ((dif_pos hx).mp on)
        rcases local_ ⟨x,hx⟩ ⟨y,hy⟩ bits with same|⟨xd,eq⟩
        · exact Or.inl same
        · exact Or.inr (Or.inr ((congrArg Subtype.val eq).trans (inner F.segment H path _ xd).symm))
      · obtain ⟨xd,en⟩:=(dif_neg hy).mp ((dif_pos hx).mp on)
        exact Or.inr ((external F sig x y en).imp_right (fun eq=>eq.trans (step x (fun o=>o.2 xd)).symm))
    · exact Or.inr ((external F sig x y ((dif_neg hx).mp on)).imp_right (fun eq=>eq.trans (step x (fun o=>hx o.1)).symm))
  let prev:=f.val.symm a.val
  have outside:prev∉R:=enters seg
  have back:T.tour prev=a.val:=(step prev (fun c=>outside c.1)).symm.trans (f.val.apply_symm_apply _)
  have other:SixSwitch.Other T prev:=by
    intro i j eq
    have cmp: T.port (i,j.succ)=a.val := (T.next_in i j).symm.trans ((congrArg T.tour eq).symm.trans back)
    exact F.off _ (cmp ▸ a.property)
  have live:G prev a.val=true:=by
    apply (actual F sig b prev a.val (fun eq=>outside (eq ▸ a.property))).mpr
    apply (dif_neg outside).mpr
    exact ⟨⟨fun i j eq=>(other i j eq).elim,fun _=>back.symm⟩,fun i q eq _=>(other i (PermissionRepairSwitch.tail q) eq).elim⟩
  have some_:=CorePlan.hidden_ring G r a.val f T.port spine
      (fun i j eq=>F.off _ (eq ▸ a.property)) bad (fun t hx=>F.off t (sub hx)) lo hi lh window edge live
      (by decide) limit budget ⟨any,fun eq=>F.segment.proper (eq_univ_of_forall (fun x=>sub (eq ▸ mem_univ x)))⟩
  obtain ⟨C,accepted,_⟩:=some_
  exact ⟨C,accepted,physical F sig b large limit C accepted⟩

theorem arena (large:2≤N)(limit:ℕ)(budget:R.card≤limit):
    ∃C,(Source.ofGraph (originalGraph (F.input sig b)) r limit).prepared=some C ∧ arity C≤limit ∧ answer C value=countCNF r (F.input sig b):=by
  have pos:0<R.card:=card_pos.mpr ⟨a.val,a.property⟩
  apply restricted F sig b large F.segment.order F.segment.close R (fun _ h=>h) ⟨a.val,a.property⟩ 0 (R.card-1)
      (Nat.zero_le _) (by omega) _ _ limit budget
  · intro x
    have bound:=position_lt F.segment.order.val a F.segment.order.property x
    rw [Fintype.card_coe] at bound
    exact iff_of_true x.property ⟨Nat.zero_le _,by omega⟩
  · intro x y _;exact Or.inl ⟨x.property,y.property⟩

#print axioms physical
#print axioms restricted
#print axioms arena
end Paper7.PermissionBridgeOrdinary.CorePlan.Physical
