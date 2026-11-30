import Paper7.RegionDemandSite
import Paper7.RegionDemandLeaf
/-! One genuine on-demand regional D2 solve with an ordinary successor
callee. Only legal full-address successor requests made by the specified
ground computation have to be answered by that callee. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] NativeNetwork.contraction NativeIntegerMonomial.contraction FileCall.Returns

def Gives (V:Decider) (v:Fin V.k) (q:Query) (f:q.x.Values) (F H:ℕ):Prop:=
  ∀k:Key q.x.limit,q.x.legal q.v k→∃t≤F,FileCall.Returns V v (Fields.word (queryFile q.x.original k))
      (Fields.word (q.x.expected f k)) t H

theorem regional (D:Decider) (d:Fin D.k) (V:Decider) (v:Fin V.k):∃Z:Decider,∃o:Fin Z.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
    ∀(q:Query) (f:q.x.Values) (M J W:ℕ) (T:ℕ→ℕ) (F H:ℕ),q.x.Ground f D d M J W T→Gives V v q f F H→
    let P:=A*(q.x.limit+M+J+1)^e
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*((1+T q.v+F:ℕ):ℝ)*(2:ℝ)^(C*(q.x.region q.v).cost) ∧
      FileCall.Returns Z o (Fields.word q.file) (Fields.word (f q.v (Source.number q.pins)).file) t (P+c*max W H):=by
  obtain ⟨L,l,H,h,gated⟩:=site D d V v
  obtain ⟨Y,y,G,g,c,C,hC,contraction⟩:=signed_clock timed_roots L l
  have source:Computes Query.file (fun q=>q.row.request):=prepared.then_ (Row.requested.computes.reindex Query.row)
  obtain ⟨Z,o,K,k,enter⟩:=feed source Y y
  obtain ⟨S,s,rowSize⟩:=prepared.size_bound;obtain ⟨B,b,fileSize⟩:=source.size_bound
  let len:=fun n:ℕ=>8*(n+1);let front:=fun n:ℕ=>K*(len n+1)^k
  let base:=fun n:ℕ=>G*(B*(len n+1)^b+n+1)^g;let localFee:=fun n:ℕ=>H*(S*(len n+1)^s+n+1)^h
  have fee:PolyBound (fun n=>front n+1+base n*(1+localFee n)+base n+c*localFee n):=by
    dsimp only [front,base,localFee,len]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee;refine ⟨Z,o,A,e,16*c,C,hC,?_⟩;intro q f M J W T F G₀ ground children
  let N:=q.x.limit+M+J;let P:=A*(N+1)^e;let cell:=f q.v (Source.number q.pins)
  let T₀:=1+T q.v+F;let W₀:=max W G₀;let r:=q.row;let bill:=H*(r.state.length+M+J+1)^h
  obtain ⟨height,law⟩:=q.ground f M J W T ground
  have each (p:ℕ) (prime:p.Prime):OriginalEntries ⟨r.region.graph,p,r.archive⟩ cell.negative cell.magnitude prime L l r.region.localBits (bill*T₀) (bill+16*W₀):=by
    intro σ i;let z:Site:=⟨r,σ,i⟩;let j:=visit ⟨r.region.graph,p,r.archive⟩ cell.negative cell.magnitude prime σ i
    obtain ⟨size_,a,start_,reply,uses,legal,count,area,acts⟩:=law σ i
    obtain ⟨t,ht,actual⟩:=gated z a (q.x.expected f) M J (T q.v) W F G₀ start_ count area acts uses (fun j hj=>children _ (legal j hj))
    have issued:=z.issued p prime cell.negative cell.magnitude
    have signed_:Leaf.signed j=localValue z cell:=congrArg (fun bs=>cell.negative i bs::cell.magnitude i bs) issued.1
    change (Leaf.signed j).length≤_ ∧ ∃t≤_,FileCall.Returns _ _ (Fields.word (Leaf.oldRequest j)) (Fields.word (Leaf.signed j)) _ _
    rw [signed_,issued.2];rw [reply] at actual;exact ⟨size_,t,ht,actual⟩
  obtain ⟨t,ht,ret⟩:=contraction r.region.budget r.region.graph r.archive cell.negative cell.magnitude r.region.localBits
    (bill*T₀) (bill+16*W₀) height (fun p _ prime _=>each p prime)
  let root:=G*(r.request.length+r.region.localBits+1)^g;let prep:=K*(q.file.length+1)^k
  obtain ⟨u,hu,ready⟩:=enter q cell.file t (root+c*(bill+16*W₀)) ret
  have U:q.x.limit≤N:=by dsimp only [N];omega
  have length_:q.file.length≤len N:=q.size.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right U 1))
  have row:r.state.length≤S*(len N+1)^s:=(rowSize q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right length_ 1) _))
  have file:r.request.length≤B*(len N+1)^b:=(fileSize q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right length_ 1) _))
  have member:(q.x.region q.v).file.length≤q.x.limit:=by
    have eq:q.x.region q.v=q.x.rows[q.v]'q.live:=by simp [Source.region,q.live]
    rw [eq];exact (q.x.extent _ (List.getElem_mem q.live)).1
  have bits:r.region.localBits≤N:=(row_charge _ 2).trans (member.trans U)
  have L0:bill≤localFee N:=by apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;change _≤S*(len N+1)^s+(q.x.limit+M+J)+1;omega
  have R0:root≤base N:=Nat.mul_le_mul_left G (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add file bits) 1) g)
  have B0:prep≤front N:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right length_ 1) _)
  have cap:front N+1+base N*(1+localFee N)+base N+c*localFee N≤P:=pay N
  have product:=Nat.mul_le_mul R0 (Nat.add_le_add_left L0 1);have high:=Nat.mul_le_mul_left c L0
  have paid:prep+1+root*(1+bill)≤P:=by omega
  let rate:ℝ:=(2:ℝ)^(C*r.region.cost)
  have one:1≤rate:=Real.one_le_rpow (by norm_num) (mul_nonneg hC (CircuitBlocks.fee_nonneg ..))
  have T1:1≤(T₀:ℝ):=by exact_mod_cast (show 1≤T₀ from by dsimp only [T₀];omega)
  have nonneg:0≤rate:=(zero_le_one' ℝ).trans one
  have inside:1+((bill*T₀:ℕ):ℝ)≤((1+bill:ℕ):ℝ)*(T₀:ℝ):=by push_cast;rw [add_mul,one_mul];exact add_le_add_right T1 _
  have realFee:(t:ℝ)≤((root*(1+bill):ℕ):ℝ)*(T₀:ℝ)*rate:=by
    change (t:ℝ)≤(root:ℝ)*(1+((bill*T₀:ℕ):ℝ))*rate at ht
    apply ht.trans;rw [Nat.cast_mul root];apply mul_le_mul_of_nonneg_right _ nonneg
    rw [mul_assoc (root:ℝ) ((1+bill:ℕ):ℝ) (T₀:ℝ)];exact mul_le_mul_of_nonneg_left inside (Nat.cast_nonneg _)
  have extra:((prep+1:ℕ):ℝ)≤((prep+1:ℕ):ℝ)*(T₀:ℝ)*rate:=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) T1).trans (le_mul_of_one_le_right (by positivity) one)
  have clock:(u:ℝ)≤((prep+1:ℕ):ℝ)+(t:ℝ):=by exact_mod_cast hu
  refine ⟨u,?_,space_mono ready ?_⟩
  · apply clock.trans;apply (add_le_add extra realFee).trans;rw [←add_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast paid) (Nat.cast_nonneg T₀)) nonneg
  · change max prep (root+c*(bill+16*W₀))≤P+16*c*W₀
    rw [Nat.mul_add,←Nat.mul_assoc c 16,Nat.mul_comm c 16];omega

end Paper7.RegionHierarchy.Deployment.Demand
#print axioms Paper7.RegionHierarchy.Deployment.Demand.regional
