import Paper7.RegionDeploymentEntry
/-! One whole regional contraction, with the original D2 recursive ordinary
machine and physical table lookups on every genuine ground-program visit.
The local specification refers to individual ground computations only. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf CircuitBlocks.Boundary.Monomial
open CircuitBlocks.Boundary.Monomial.SourceGraph CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] NativeNetwork.contraction NativeIntegerMonomial.contraction Files.Prints FileCall.Returns

structure Cell (r:Region) where
  negative:Sign r.graph
  magnitude:Magnitude r.graph

def Cell.value {r:Region} (f:Cell r):ℤ:=NativeNetwork.contraction (network r.graph (entries f.negative f.magnitude))
def Cell.file {r:Region} (f:Cell r):Word:=NativeCRTIntegerFile.file r.budget f.value
def Region.cost (r:Region):ℝ:=CircuitBlocks.fee r.graph.E (degree r.graph)
def localValue (s:Site) (f:Cell s.row.region):Word:=f.negative s.index s.spins::f.magnitude s.index s.spins

def Local (r:Row) (f:Cell r.region) (D:Decider) (d:Fin D.k) (val_:Key r.U→Word) (legal:Key r.U→Prop) (M J T W:ℕ):Prop:=
  ∀σ i,let s:Site:=⟨r,σ,i⟩
  (localValue s f).length≤r.region.localBits ∧ ∃a:Dialogue r.U,
    a.source=s.argument ∧ a.reply=localValue s f ∧ a.Uses val_ ∧
    (∀j,j+1<a.count→legal (a.op j).key) ∧ a.count≤J ∧ a.Extent M ∧ a.Runs D d T W

theorem regional_row (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
    ∀(r:Row) (f:Cell r.region) (v:Key r.U→Word) (legal:Key r.U→Prop) (M J T W:ℕ),
      f.value.natAbs≤2^r.region.budget→Local r f D d v legal M J T W→
      (∀k,legal k→fetched k r.table_=v k)→
      let P:=A*(r.state.length+M+J+1)^e
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*r.region.cost) ∧
        FileCall.Returns Z o (Fields.word r.state) (Fields.word f.file) t (P+c*W):=by
  obtain ⟨L,l,H,h,local_⟩:=actual_site D d
  obtain ⟨V,a,G,g,c,C,hC,contract⟩:=signed_clock timed_roots L l
  obtain ⟨Z,o,K,k,front⟩:=forward Row.requested V a
  obtain ⟨B,b,size_⟩:=Row.requested.size_bound
  let prep:=fun n:ℕ=>K*(n+1)^k
  let base:=fun n:ℕ=>G*(B*(n+1)^b+n+1)^g
  let lookup:=fun n:ℕ=>H*(n+1)^h
  have fee:PolyBound (fun n=>prep n+1+base n*(1+lookup n)+base n+c*lookup n):=by
    dsimp only [prep,base,lookup];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee;refine ⟨Z,o,A,e,16*c,C,hC,?_⟩
  intro r f val_ legal M J T W height localLaw ready
  let n:=r.state.length+M+J;let bill:=lookup n;let P:=A*(n+1)^e
  have all_ (q:ℕ) (prime:q.Prime):OriginalEntries ⟨r.region.graph,q,r.archive⟩ f.negative f.magnitude prime L l r.region.localBits (bill*(T+1)) (bill+16*W):=by
    intro σ i;let s:Site:=⟨r,σ,i⟩;let j:=visit ⟨r.region.graph,q,r.archive⟩ f.negative f.magnitude prime σ i
    obtain ⟨sz,a,orig,output,uses,edges,cnt,area,go⟩:=localLaw σ i
    obtain ⟨t,ht,ret⟩:=local_ s val_ a M J T W orig uses (fun k h=>ready _ (edges k h)) cnt area go
    have issued:=s.issued q prime f.negative f.magnitude
    have signed_:Leaf.signed j=localValue s f:=congrArg (fun bs=>f.negative i bs::f.magnitude i bs) issued.1
    change (Leaf.signed j).length≤_ ∧ ∃t≤_,FileCall.Returns _ _ (Fields.word (Leaf.oldRequest j)) (Fields.word (Leaf.signed j)) _ _
    rw [signed_,issued.2];rw [output] at ret;exact ⟨sz,t,ht,ret⟩
  obtain ⟨t,ht,called⟩:=contract r.region.budget r.region.graph r.archive f.negative f.magnitude r.region.localBits
    (bill*(T+1)) (bill+16*W) height (fun q _ prime _=>all_ q prime)
  let own:=G*(r.request.length+r.region.localBits+1)^g;let initial:=K*(r.state.length+1)^k
  obtain ⟨u,hu,hz⟩:=front r (Fields.word f.file) t (own+c*(bill+16*W)) called
  let F:ℝ:=(2:ℝ)^(C*r.region.cost)
  have F1:1≤F:=Real.one_le_rpow (by norm_num) (mul_nonneg hC (CircuitBlocks.fee_nonneg ..))
  have F0:0≤F:=by linarith
  have size:r.state.length≤n:=by dsimp only [n];omega
  have length_:r.request.length≤B*(n+1)^b:=(size_ r).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) _))
  have localBits:r.region.localBits≤n:=(row_charge r.region 2).trans (r.input_limits.1.trans size)
  have p:initial≤prep n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) k)
  have g0:own≤base n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add length_ localBits) 1) g)
  have allPrices:prep n+1+base n*(1+bill)+base n+c*bill≤P:=pay n
  have plus:initial+1+own*(1+bill)≤P:=by have z:=Nat.mul_le_mul_right (1+bill) g0;omega
  have memory:max initial (own+c*(bill+16*W))≤P+(16*c)*W:=by rw [Nat.mul_add,←Nat.mul_assoc c 16,Nat.mul_comm c 16];omega
  have t0:(t:ℝ)≤(own:ℝ)*(1+(bill:ℝ)*((T:ℝ)+1))*F:=by
    change (t:ℝ)≤(own:ℝ)*(1+((bill*(T+1):ℕ):ℝ))*F at ht
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using ht
  have t1:(t:ℝ)≤((own*(1+bill):ℕ):ℝ)*(1+(T:ℝ))*F:=by
    apply t0.trans;apply mul_le_mul_of_nonneg_right _ F0;push_cast
    have s:1+(bill:ℝ)*((T:ℝ)+1)≤(1+(bill:ℝ))*(1+(T:ℝ)):=by nlinarith only [(Nat.cast_nonneg T:(0:ℝ)≤T)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left s (Nat.cast_nonneg own)
  have walk:((initial+1:ℕ):ℝ)≤((initial+1:ℕ):ℝ)*(1+(T:ℝ))*F:=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right (Nat.cast_nonneg T))).trans (le_mul_of_one_le_right (by positivity) F1)
  change u ≤ initial+1+t at hu
  refine ⟨u,?_,space_mono hz memory⟩
  calc
    (u:ℝ)≤((initial+1:ℕ):ℝ)+(t:ℝ):=by exact_mod_cast hu
    _≤((initial+1:ℕ):ℝ)*(1+(T:ℝ))*F+((own*(1+bill):ℕ):ℝ)*(1+(T:ℝ))*F:=add_le_add walk t1
    _=((initial+1+own*(1+bill):ℕ):ℝ)*(1+(T:ℝ))*F:=by push_cast;ring
    _≤(P:ℝ)*(1+(T:ℝ))*F:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr plus) (by positivity)) F0

end Paper7.RegionHierarchy.Deployment
#print axioms Paper7.RegionHierarchy.Deployment.regional_row
