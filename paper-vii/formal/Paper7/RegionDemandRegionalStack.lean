import Paper7.RegionDemandGroundSite
import Paper7.RegionDemandD2Install
import Paper7.RegionDemandFixedPath
/-! A full arbitrary-network region on the one shared physical stack.
The public original query is decoded to D2, while every adaptive ground
access enters the very same regional entry address with the full key. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Dynamic
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames
open Suspend (One Run)

noncomputable def toll (K:ℕ) (r:Region):ℕ:=⌈(K:ℝ)*r.cost⌉₊
def Stage (R:Routine) (phase:ℕ) (D:Decider) (d:Fin D.k) (A e K:ℕ):Prop:=
  ∀(q:Demand.Query) (f:q.x.Values) (M J W:ℕ) (T:ℕ→ℕ),q.x.Ground f D d M J W T→
    let P:=A*(q.x.limit+M+J+W+1)^e
    ∀F level:ℕ,(∀k:Key q.x.limit,∀edge:q.x.legal q.v k,
      Run R P P F level (enter phase (q.child k edge).file) (q.x.expected f k))→
    Run R P P (2^toll K (q.x.region q.v)*(P*(1+T q.v+F))) (level+q.x.limit+9)
      (enter phase q.file) (f q.v (Source.number q.pins)).file

def RootSite (d2:ℕ):=Emitter Demand.Query.file (fun q=>Event.advance (enter d2 q.row.request))
theorem root_site (d2:ℕ):Nonempty (RootSite d2):=by
  let raw:=fun q:Demand.Query=>q.row.request
  have source:Computes Demand.Query.file raw:=prepared.then_ (Row.requested.computes.reindex Demand.Query.row)
  exact emit (source.then_ (((enter_file d2 (copy raw)).tag false).tag false).computes)

attribute [local irreducible] NativeNetwork.contraction NativeIntegerMonomial.contraction Batch.Measured.bare
set_option maxHeartbeats 1000000 in
theorem regional {ops:Fin n→Routine} {D:Decider} {d:Fin D.k} (m:Table ops) (i d2 site act:Fin n)
    (entry:RootSite d2) (selected:ops i=entry.routine) (body:BatchFrames.Solver ops d2 site) (ground:GroundFrames.GroundCode ops i site act D d):
    ∃A e K:ℕ,Stage m.routine i D d A e K:=by
  obtain ⟨H,h,gated⟩:=ground.site m;obtain ⟨G,g,K,solve⟩:=body.signed m
  obtain ⟨V,v,start⟩:=local_bound m i entry selected
  have raw:Computes Demand.Query.file (fun q=>q.row.request):=prepared.then_ (Row.requested.computes.reindex Demand.Query.row)
  obtain ⟨S,s,rowSize⟩:=prepared.size_bound;obtain ⟨B,b,fileSize⟩:=raw.size_bound
  let len:=fun x:ℕ=>8*(x+1);let front:=fun n:ℕ=>V*(len n+1)^v
  let base:=fun n:ℕ=>G*(B*(len n+1)^b+n+1)^g;let localFee:=fun n:ℕ=>H*(S*(len n+1)^s+n+1)^h
  have poly:PolyBound (fun n=>front n+localFee n+base n*(1+localFee n)+base n):=by
    dsimp only [front,base,localFee,len];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨A,e,K,?_⟩;intro q f M J W T law;dsimp only;intro F level children
  let N:=q.x.limit+M+J+W;let P:=A*(N+1)^e;let cell:=f q.v (Source.number q.pins);let r:=q.row
  let B₀:=1+T q.v+F;let bill:=H*(r.state.length+M+J+W+1)^h;let S₀:=G*(r.request.length+r.region.localBits+1)^g
  let prep:=V*(q.file.length+1)^v
  have U:q.x.limit≤N:=by dsimp only [N];omega
  have length_:q.file.length≤len N:=q.size.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right U 1))
  have row:r.state.length≤S*(len N+1)^s:=(rowSize q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right length_ 1) _))
  have file:r.request.length≤B*(len N+1)^b:=(fileSize q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right length_ 1) _))
  have member:(q.x.region q.v).file.length≤q.x.limit:=by
    have eq:q.x.region q.v=q.x.rows[q.v]'q.live:=by simp [Source.region,q.live]
    rw [eq];exact (q.x.extent _ (List.getElem_mem q.live)).1
  have edges:r.region.graph.E≤q.x.limit:=(row_charge _ 3).trans member
  have bits:r.region.localBits≤N:=(row_charge _ 2).trans (member.trans U)
  have loc:bill≤localFee N:=by apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;change _≤S*(len N+1)^s+(q.x.limit+M+J+W)+1;omega
  have root_:S₀≤base N:=Nat.mul_le_mul_left G (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add file bits) 1) g)
  have pre:prep≤front N:=Nat.mul_le_mul_left V (Nat.pow_le_pow_left (Nat.add_le_add_right length_ 1) v)
  have cap:front N+localFee N+base N*(1+localFee N)+base N≤P:=pay N
  obtain ⟨size,grounded⟩:=q.ground f M J W T law
  have old (p:ℕ) (prime:p.Prime):BatchFrames.SignedInput m.routine site ⟨r.region.graph,p,r.archive⟩ cell.negative cell.magnitude prime
      r.region.localBits P P (bill*B₀) (level+1):=by
    intro σ idx;let z:Site:=⟨r,σ,idx⟩;let job:=visit ⟨r.region.graph,p,r.archive⟩ cell.negative cell.magnitude prime σ idx
    obtain ⟨digits,a,begin_,reply,uses,legal,count,area,runs⟩:=grounded σ idx
    have play:=gated z a (q.x.expected f) M J (T q.v) W P P F level begin_ count area runs uses
      (show bill≤P by omega) (show bill≤P by omega) (fun j hj=>children _ (legal j hj))
    have issued:=z.issued p prime cell.negative cell.magnitude
    have ans:Leaf.signed job=localValue z cell:=congrArg (fun bs=>cell.negative idx bs::cell.magnitude idx bs) issued.1
    change (Leaf.signed job).length≤_ ∧ Run _ _ _ _ _ (enter site (Leaf.oldRequest job)) (Leaf.signed job)
    rw [ans,issued.2];rw [reply] at play;exact ⟨digits,play⟩
  obtain ⟨t,ht,body_⟩:=solve r.region.budget r.region.graph r.archive cell.negative cell.magnitude r.region.localBits P P (bill*B₀) (level+1)
    size (show S₀≤P by omega) (show S₀≤P by omega) (fun p _ prime _=>old p prime)
  have opening:=start q P P (show prep≤P by omega) (show prep≤P by omega)
  have all_:=Suspend.advance opening body_
  let ray:=(2:ℝ)^((K:ℝ)*r.region.cost)
  have ray1:1≤ray:=NativeDfsActive.Rate.gain_one ..
  have bpos:1≤(B₀:ℝ):=by exact_mod_cast (show 1≤B₀ by dsimp only [B₀];omega)
  have inc:1+((bill*B₀:ℕ):ℝ)≤((1+bill:ℕ):ℝ)*(B₀:ℝ):=by push_cast;rw [add_mul,one_mul];exact add_le_add_right bpos _
  have use:(t:ℝ)≤((S₀*(1+bill):ℕ):ℝ)*(B₀:ℝ)*ray:=by
    change (t:ℝ)≤(S₀:ℝ)*(1+((bill*B₀:ℕ):ℝ))*ray at ht
    apply ht.trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left inc (Nat.cast_nonneg S₀)) (zero_le_one.trans ray1)).trans_eq
    push_cast;ring
  have head:(prep:ℝ)≤prep*B₀*ray:=(le_mul_of_one_le_right (Nat.cast_nonneg _) bpos).trans (le_mul_of_one_le_right (by positivity) ray1)
  have funded:prep+S₀*(1+bill)≤P:=by have:=Nat.mul_le_mul root_ (Nat.add_le_add_left loc 1);omega
  have paid:((prep+t:ℕ):ℝ)≤(P:ℝ)*B₀*ray:=by
    rw [Nat.cast_add];apply (add_le_add head use).trans
    rw [←add_mul,←add_mul,←Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr funded) (Nat.cast_nonneg _)) (zero_le_one.trans ray1)
  have lift:ray≤((2^toll K r.region:ℕ):ℝ):=by
    rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have price:prep+t≤2^toll K r.region*(P*B₀):=by
    have cast_:((prep+t:ℕ):ℝ)≤((2^toll K r.region*(P*B₀):ℕ):ℝ):=by
      rw [Nat.cast_mul,Nat.cast_mul P,mul_comm ((2^toll K r.region:ℕ):ℝ)]
      exact paid.trans (mul_le_mul_of_nonneg_left lift (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    exact_mod_cast cast_
  exact all_.weaken price (show r.region.graph.E+(level+1)+8≤level+q.x.limit+9 by omega)

end Paper7.RegionHierarchy.Deployment.Demand.Dynamic
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Dynamic.regional
