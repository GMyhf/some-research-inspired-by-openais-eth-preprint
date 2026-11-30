import Paper7.MainUniformFixedDensity

/-! A single ordinary batch controller collects charged variable-length
answers. Each callback uses the original root budget, including the full
intermediate input, and the entire concatenated output remains charged. -/
noncomputable section
namespace Paper7.MainUniform.WorkTape
open NativeDfsControl NativeDfsControl.Files Numbers SumDispatch NativeDfsBatch
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
variable {α:Type}
theorem batch (bill:α→ℕ) (ctx:α→Word) (n:α→ℕ) (f:(x:α)→Fin (n x)→Word)
    (pos:∀x,0<n x) (small:∀x,(ctx x).length+n x≤bill x)
    (items:Priced (bill∘Sigma.fst) (key ctx (n:=n)) (fun z=>f z.1 z.2)):
    Priced bill (fun x=>pair (ctx x) (tally (n x))) (fun x=>(List.ofFn (f x)).flatten):=by
  obtain ⟨D,o,A,e,go⟩:=items;obtain ⟨Z,z,B,b,collect⟩:=NativeDfsBatch.ordinary D o
  let T:=fun N=>A*(N+1)^e;let L:=fun N=>N*(3*N+1+T N);let Q:=fun N=>B*(3*N+1+L N+1)^b
  have poly:PolyBound (fun N=>(N+1)*(Q N+28*T N)+Q N+16*T N):=by
    dsimp only [Q,L,T];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,pay⟩:=poly;refine ⟨Z,z,C,c,?_⟩;intro x
  let p:NativeDfsBatch.Problem:=⟨ctx x,n x⟩;let N:=bill x;let xs:=fun j=>if h:j<n x then f x ⟨j,h⟩ else []
  have sum_:(ctx x).length+n x≤N:=small x
  have src:p.source.length≤3*N+1:=by
    change (pair (ctx x) (tally (n x))).length≤_;rw [NativeDfsLeaf.Product.pair_size];simp only [tally,List.length_replicate];omega
  have calls (j:ℕ) (hj:j<n x):∃t≤T N,FileCall.Returns D o (Fields.word (pair (ctx x) (tally j))) (Fields.word (xs j)) t (T N):=by
    obtain ⟨t,ht,ret⟩:=go ⟨x,⟨j,hj⟩⟩;rw [show xs j=f x ⟨j,hj⟩ from dif_pos hj]
    exact ⟨t,ht,ret⟩
  have per (j:ℕ) (hj:j<n x):(xs j).length≤3*N+1+T N:=by
    obtain ⟨t,ht,ret⟩:=calls j hj;have lim:=returned_length ret
    rw [NativeDfsLeaf.Product.pair_size] at lim;simp only [tally,List.length_replicate] at lim;omega
  have tot:(collected xs (n x)).length≤L N:=(collected_bound xs (n x) _ per).trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨t,ht,ret⟩:=collect p xs (T N) (T N) (pos x) calls
  have cost:B*(p.source.length+(collected xs (n x)).length+1)^b≤Q N:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b)
  have time:t≤(N+1)*(Q N+28*T N):=ht.trans (Nat.mul_le_mul (show n x+1≤N+1 by omega) (Nat.add_le_add_right cost _))
  have fit:(N+1)*(Q N+28*T N)+Q N+16*T N≤C*(N+1)^c:=pay N
  have eq_:collected xs (n x)=(List.ofFn (f x)).flatten:=by
    change (List.range (n x)).flatMap xs=_;rw [←List.map_coe_finRange,List.flatMap_map,List.ofFn_eq_map,←List.flatMap_def]
    apply List.flatMap_congr;intro j _;simp only [xs,dif_pos j.isLt]
  change FileCall.Returns _ _ _ (Fields.word (collected xs (n x))) _ _ at ret
  refine ⟨t,by change t≤C*(N+1)^c;omega,?_⟩
  dsimp only;rw [←eq_];exact space_mono ret (show B*(p.source.length+(collected xs (n x)).length+1)^b+16*T N≤C*(N+1)^c by omega)
end Paper7.MainUniform.WorkTape
#print axioms Paper7.MainUniform.WorkTape.batch
