import Paper7.RegionDeploymentSources
import Paper7.RegionDeploymentDialogue
import Paper7.NativeDfsCombinedPort
import Paper7.NativeDfsFileForward
/-! The D2 caller's original combined vertex ID and increasing incidence
suffix go directly into the local program. Only predecessor requests that
this program really emits are read from the stored table. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsNetwork.Directory.Creation NativeDfsLeaf
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Site where
  row:Row
  assignment:Fin row.region.graph.E→Bool
  index:Fin (row.region.graph.V+row.region.graph.H)

def Site.spins (s:Site):Word:=rowEntry s.row.region.graph.x s.row.region.graph.y (fun _ bs=>bs) (fun _ bs=>bs) s.assignment s.index
def Site.port (s:Site):Word:=pair (CircuitEncoding.Code.field (originWidth (s.row.region.graph.V+s.row.region.graph.H) s.row.region.graph.E) s.index.val) s.spins
def Site.source (s:Site):Word:=pair s.row.archive s.port
def Site.argument (s:Site):Word:=pair s.row.localContext s.port

theorem Site.issued (s:Site) (a:ℕ) (p:a.Prime) (sign:Sign s.row.region.graph) (b:Magnitude s.row.region.graph):
    let j:=visit ⟨s.row.region.graph,a,s.row.archive⟩ sign b p s.assignment s.index
    j.spins=s.spins ∧ Leaf.oldRequest j=s.source:=by
  let z:Task:=⟨s.row.region.graph,a,s.row.archive⟩
  have eq:=OwnerFile.combined_port (problem z (entries sign b)).geom (fun _ bs=>bs) s.assignment s.index
  refine ⟨eq.symm,?_⟩;exact congrArg (fun bs=>pair s.row.archive (pair (CircuitEncoding.Code.field (originWidth (z.g.V+z.g.H) z.g.E) s.index.val) bs)) eq.symm

theorem Row.input_limits (r:Row):r.region.file.length≤r.state.length ∧ (bank r.table_).length≤r.state.length ∧ r.U≤r.state.length:=by
  simp only [Row.state,tail_cons,Product.pair_size,tally,List.length_replicate]
  omega

theorem Site.size_bound:∃A e:ℕ,∀s:Site,s.source.length≤A*(s.row.state.length+1)^e:=by
  obtain ⟨K,k,archive_⟩:=Row.archived.size_bound
  have fee:PolyBound (fun n=>2*(K*(n+1)^k)+100*(n+1)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee;refine ⟨A,e,?_⟩;intro s
  let r:=s.row;let g:=r.region.graph;let n:=r.state.length
  have dim (i:Fin 6):r.region.params i≤n:=(row_charge r.region i).trans r.input_limits.1
  have el:g.E≤n:=dim 3;have vl:g.V≤n:=dim 4;have hl:g.H≤n:=dim 5
  have spin:s.spins.length≤g.E:=by
    let z:Task:=⟨g,2,r.archive⟩;let sg:Sign g:=fun _ _=>false;let mg:Magnitude g:=fun _ _=>[]
    have issued:=s.issued 2 Nat.prime_two sg mg;rw [←issued.1];apply port_length
  have a:r.archive.length≤K*(n+1)^k:=archive_ r
  rw [Site.source,Site.port,Product.pair_size,Product.pair_size,CircuitEncoding.Code.field_length]
  change 2*r.archive.length+(2*(7*(g.V+g.H)+24*g.E+1)+s.spins.length+1)+1≤A*(n+1)^e
  exact (show _≤2*(K*(n+1)^k)+100*(n+1) by omega).trans (pay n)

theorem actual_site (D:Decider) (d:Fin D.k):
    ∃L:Decider,∃l:Fin L.k,∃A e:ℕ,∀(s:Site) (v:Key s.row.U→Word) (a:Dialogue s.row.U)
      (M J T W:ℕ),a.source=s.argument→a.Uses v→
      (∀i,i+1<a.count→fetched (a.op i).key s.row.table_=v (a.op i).key)→
      a.count≤J→a.Extent M→a.Runs D d T W→
      let P:=A*(s.row.state.length+M+J+1)^e
      ∃t≤P*(T+1),FileCall.Returns L l (Fields.word s.source) (Fields.word a.reply) t (P+16*W):=by
  obtain ⟨Q,q,B,b,run_⟩:=actual_dialogue D d
  let prepared:=fun s:Site=>pack s.row.U (bank s.row.table_) (began s.argument)
  let old:=copy Site.source
  have data:Prints Site.source prepared:=old.first.second.first.both (old.first.second.second.both ((old.first.first.both old.second).tag false))
  obtain ⟨L,l,K,k,front⟩:=forward data Q q;obtain ⟨H,h,sz⟩:=Site.size_bound
  let cost:=fun n:ℕ=>B*(n+1)^b
  let prefixFee:=fun n:ℕ=>K*(H*(n+1)^h+1)^k
  have fee:PolyBound (fun n=>prefixFee n+1+(n+1)*(cost n+28)+cost n):=by
    dsimp only [prefixFee,cost];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee;refine ⟨L,l,A,e,?_⟩
  intro s v a M J T W raw uses ready cnt extent acts
  let n:=s.row.state.length+M+J;let P:=A*(n+1)^e
  obtain ⟨t,ht,ok⟩:=run_ a s.row.table_ v M T W uses ready extent acts;rw [raw] at ok
  let fee_:=B*((bank s.row.table_).length+M+1)^b
  have clo:fee_≤cost n:=by apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;have:=s.row.input_limits.2.1;change _≤s.row.state.length+M+J+1;omega
  obtain ⟨u,hu,hz⟩:=front s (Fields.word a.reply) t (fee_+16*W) ok
  let start:=K*(s.source.length+1)^k
  have n0:s.row.state.length≤n:=by dsimp only [n];omega
  have front_:start≤prefixFee n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right ((sz s).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right n0 1) _))) _) _)
  have price:prefixFee n+1+(n+1)*(cost n+28)+cost n≤P:=pay n
  have Jn:a.count+1≤n+1:=by dsimp only [n];omega
  have head:fee_+28*T≤(cost n+28)*(T+1):=by rw [Nat.add_mul,Nat.mul_add (cost n),Nat.mul_add 28];omega
  have bound:t≤((n+1)*(cost n+28))*(T+1):=ht.trans ((Nat.mul_le_mul Jn head).trans_eq (Nat.mul_assoc ..).symm)
  have paid:start+1+(n+1)*(cost n+28)≤P:=by omega
  have prefix_:start+1≤(start+1)*(T+1):=Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have total:=Nat.mul_le_mul_right (T+1) paid
  rw [Nat.add_mul] at total
  change u≤start+1+t at hu
  exact ⟨u,by change u≤P*(T+1);omega,space_mono hz (by change max start (fee_+16*W)≤P+16*W;omega)⟩

end Paper7.RegionHierarchy.Deployment
#print axioms Paper7.RegionHierarchy.Deployment.actual_site
