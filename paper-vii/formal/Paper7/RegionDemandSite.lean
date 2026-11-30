import Paper7.RegionDemandDialogue
import Paper7.RegionDeploymentEntry
/-! Feed D2's actual combined vertex number and original ordered port suffix
to the ground program. Successors receive the original region file and all
requested interface bits, even for large interfaces. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem site_request:Prints Site.source (fun s=>pair s.row.origin (began s.argument)):=by
  let old:=copy Site.source
  exact old.first.first.first.both ((old.first.first.both old.second).tag false)

theorem site (D:Decider) (d:Fin D.k) (V:Decider) (v:Fin V.k):∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,
    ∀(s:Site) (a:Dialogue s.row.U) (value:Key s.row.U→Word) (M J T W K S:ℕ),
    a.source=s.argument→a.count≤J→a.Extent M→a.Runs D d T W→a.Uses value→
    (∀j,j+1<a.count→∃t≤K,FileCall.Returns V v (Fields.word (queryFile s.row.origin (a.op j).key))
      (Fields.word (value (a.op j).key)) t S)→
    let P:=A*(s.row.state.length+M+J+1)^e
    ∃t≤P*(1+T+K),FileCall.Returns Z o (Fields.word s.source) (Fields.word a.reply) t (P+16*max W S):=by
  obtain ⟨S,si,B,b,walk⟩:=dialogue D d V v
  obtain ⟨Z,o,K,k,enter⟩:=forward site_request S si;obtain ⟨G,g,span_⟩:=Site.size_bound
  let start_:=fun n:ℕ=>K*(G*(n+1)^g+1)^k;let whole:=fun n:ℕ=>B*(n+1)^b
  have poly:PolyBound (fun n=>start_ n+1+whole n):=by
    dsimp only [start_,whole]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨Z,o,A,e,?_⟩;intro s a value M J T W F H orig cnt ext runs uses children
  let N:=s.row.state.length+M+J;let P:=A*(N+1)^e;let pre:=K*(s.source.length+1)^k;let cost:=B*(s.row.origin.length+M+J+1)^b
  have small:s.row.origin.length≤s.row.state.length:=by unfold Row.state;rw [Product.pair_size,Product.pair_size];omega
  have L:s.row.state.length≤N:=by dsimp only [N];omega
  have short_:s.source.length≤G*(N+1)^g:=(span_ s).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right L 1) g))
  have tail:cost≤whole N:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by dsimp only [N];omega) b)
  have initial:pre≤start_ N:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right short_ 1) k)
  have bound:start_ N+1+whole N≤P:=pay N;have joined:pre+1+cost≤P:=by omega
  obtain ⟨t,ht,ret⟩:=walk s.row.origin a value M J T W F H cnt ext runs uses children
  rw [orig] at ret
  obtain ⟨u,hu,ok⟩:=enter s (Fields.word a.reply) t (cost+16*max W H) ret
  have plus:pre+1≤(pre+1)*(1+T+F):=Nat.le_mul_of_pos_right _ (by omega)
  have invoice:=Nat.mul_le_mul_right (1+T+F) joined;rw [Nat.add_mul] at invoice
  change u≤pre+1+t at hu;change t≤cost*(1+T+F) at ht
  exact ⟨u,show u≤P*(1+T+F) by omega,space_mono ok (show max pre (cost+16*max W H)≤P+16*max W H by omega)⟩

end Paper7.RegionHierarchy.Deployment.Demand
#print axioms Paper7.RegionHierarchy.Deployment.Demand.site
