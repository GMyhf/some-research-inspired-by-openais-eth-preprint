import Paper7.RegionDemandRecord
import Paper7.RegionDeploymentLocalCost
/-! A single original region query. The ordinary program locates its record,
creates its actual D2 input and obtains the full signed contraction. For a
region without successors the running time contains no interface enumeration. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Query extends Address where
  pins:Word
  fits:pins.length=(x.region v).ports

def Query.file (q:Query):Word:=pair q.x.original (pair (tally q.v) q.pins)
def Query.row (q:Query):Row:=⟨q.x.limit,q.x.original,q.v,q.x.region q.v,[],q.pins,[]⟩

theorem prepared:Computes Query.file (fun q=>q.row.state):=by
  let rd:=copy Query.file
  have dir:Prints Query.file (fun q=>q.toAddress.file):=rd.second.first.both rd.first.second
  have label:Computes Query.file (fun q=>(q.x.region q.v).file):=
    dir.computes.then_ (record.reindex Query.toAddress)
  have rows:Computes Query.file (fun q=>tailFile [q.x.region q.v]):=label.both (constant Query.file []).computes
  have u:Prints Query.file (fun q=>tally q.x.limit):=rd.first.length_.successor.successor
  exact (u.both rd.first).computes.both (rd.second.first.computes.both
    (rows.both ((rd.second.second.both (constant Query.file [])).computes)))

theorem Query.size (q:Query):q.file.length≤8*(q.x.limit+1):=by
  have src:q.x.original.length≤q.x.limit:=by unfold Source.limit;omega
  have name:q.v≤q.x.limit:=q.live.le.trans q.x.all_count
  have pins:q.pins.length≤q.x.limit:=q.fits.trans_le (q.x.port_limit q.v)
  rw [Query.file,Product.pair_size,Product.pair_size];simp only [tally,List.length_replicate];omega

theorem feed {α:Type u} {x y:α→Word} (written:Computes x y) (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,∀(v:α) (z:Word) (t W:ℕ),FileCall.Returns D d (Fields.word (y v)) (Fields.word z) t W→
    let P:=A*((x v).length+1)^e
    ∃u≤P+1+t,FileCall.Returns Z o (Fields.word (x v)) (Fields.word z) u (max P W):=by
  obtain ⟨S,i,A,e,before⟩:=written;refine ⟨call S i D,Preparation.slot i d,A,e,?_⟩;intro v z t W run_
  obtain ⟨s,hs,left⟩:=before v
  obtain ⟨u,hu,ret⟩:=FileCall.executed S i D d _ _ _ s t _ W left run_
  exact ⟨u,by omega,ret⟩

theorem Query.ground {D:Decider} {d:Fin D.k} (q:Query) (f:q.x.Values) (M J W:ℕ) (T:ℕ→ℕ)
    (g:q.x.Ground f D d M J W T):
    let k:=Source.number q.pins
    (f q.v k).value.natAbs≤2^q.row.region.budget ∧
    Local q.row (f q.v k) D d (q.x.expected f) (q.x.legal q.v) M J (T q.v) W:=by
  let k:=Source.number q.pins;have b:=Source.recover q.pins
  have ok:k<q.x.entries q.v:=by change k<2^(q.x.region q.v).ports;rw [←q.fits];exact b.1
  have canon:MaskFile.mask (q.x.region q.v).ports k=q.pins:=by rw [←q.fits];exact b.2
  obtain ⟨height,local_⟩:=g q.v q.live k ok
  refine ⟨height,?_⟩;intro σ i;obtain ⟨sz,a,orig,reply,uses,legal,cnt,room,acts⟩:=local_ σ i
  refine ⟨sz,a,?_,reply,uses,legal,cnt,room,acts⟩
  apply orig.trans;unfold Site.argument Row.localContext Source.plain Query.row;rw [canon];rfl

theorem leaf (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
    ∀(q:Query) (f:q.x.Values) (M J W:ℕ) (T:ℕ→ℕ),q.x.Ground f D d M J W T→(q.x.region q.v).successors=[]→
    let P:=A*(q.x.limit+M+J+1)^e
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*q.x.rowPrice C T q.v ∧ FileCall.Returns Z o (Fields.word q.file)
      (Fields.word (f q.v (Source.number q.pins)).file) t (P+c*W):=by
  obtain ⟨L,l,H,h,c,C,hC,contract⟩:=regional_row D d
  obtain ⟨S,i,B,b,enter⟩:=feed prepared L l;obtain ⟨J,j,length_⟩:=prepared.size_bound
  let bytes:=fun n:ℕ=>8*(n+1)
  let incoming:=fun n:ℕ=>B*(bytes n+1)^b
  let regional:=fun n:ℕ=>H*(J*(bytes n+1)^j+n+1)^h
  have fee:PolyBound (fun n=>incoming n+1+regional n):=by
    dsimp only [incoming,regional,bytes]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee;refine ⟨S,i,A,e,c,C,hC,?_⟩;intro q f M K W T g isolated
  let N:=q.x.limit+M+K;let P:=A*(N+1)^e;let v:=f q.v (Source.number q.pins)
  obtain ⟨height,local_⟩:=q.ground f M K W T g
  obtain ⟨t,ht,ret⟩:=contract q.row v (q.x.expected f) (q.x.legal q.v) M K (T q.v) W height local_ (by
    intro k legal;have mem:=legal.1;rw [isolated] at mem;exact (List.not_mem_nil mem).elim)
  let r:=H*(q.row.state.length+M+K+1)^h;let p:=B*(q.file.length+1)^b
  obtain ⟨u,hu,ready⟩:=enter q v.file t (r+c*W) ret
  have U:q.x.limit≤N:=by dsimp only [N];omega
  have sz:q.file.length≤bytes N:=q.size.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right U 1))
  have area:q.row.state.length≤J*(bytes N+1)^j:=(length_ q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right sz 1) _))
  have rr:r≤regional N:=by apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;change _≤J*(bytes N+1)^j+(q.x.limit+M+K)+1;omega
  have pp:p ≤ incoming N:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right sz 1) _)
  have cap:incoming N+1+regional N≤P:=pay N
  have total:p+1+r≤P:=by omega
  have steps:(u:ℝ)≤((p+1:ℕ):ℝ)+(t:ℝ):=by exact_mod_cast hu
  have price:=q.x.price_one hC T q.v
  have gain:(t:ℝ)≤(r:ℝ)*q.x.rowPrice C T q.v:=by simpa only [Source.rowPrice,mul_assoc] using ht
  have front:((p+1:ℕ):ℝ)≤((p+1:ℕ):ℝ)*q.x.rowPrice C T q.v:=le_mul_of_one_le_right (Nat.cast_nonneg _) price
  refine ⟨u,?_,space_mono ready (show max p (r+c*W)≤P+c*W by omega)⟩
  apply steps.trans;apply (add_le_add front gain).trans;rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ ((zero_le_one' ℝ).trans price);exact_mod_cast total

end Paper7.RegionHierarchy.Deployment.Demand
#print axioms Paper7.RegionHierarchy.Deployment.Demand.leaf
