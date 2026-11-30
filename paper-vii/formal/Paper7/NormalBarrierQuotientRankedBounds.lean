import Paper7.NormalBarrierQuotientBranch
import Paper7.NormalBarrierQuotientOriginalRecovery
import Paper7.NormalBarrierTracePhysicalRanked

/-! The true extension field size is at most 4(w+1)2^r. The naked-gate
preprocessor and both branch selectors preserve the separate polynomial
factors in the time and every-clock work-space estimates. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.RankedBounds
open QuadraticVerifier BinaryModulus.Physical NativeDfsControl NativeDfsControl.Files
open CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem schedule {out : Hidden.Job→Word}
    (run_ : ScaledRounds.Runs FromRank.source_ out (fun x=>(2^Hidden.K x)^2) (fun x=>2^Hidden.K x)) :
    ScaledRounds.Runs FromRank.source_ out (fun x=>4^x.r) (fun x=>2^x.r) := by
  obtain ⟨D,o,A,a,go⟩:=run_
  have poly : PolyBound (fun n=>16*(n+1)^2*(A*(n+1)^a)) := by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨B,b,bill⟩:=poly;refine ⟨D,o,B,b,?_⟩;intro x
  let n:=(FromRank.source_ x).length
  let P:=A*(n+1)^a
  let E:=2^x.r
  let Q:=2^Hidden.K x
  have w : x.w≤n := by
    change x.w≤(Files.pair (ExplicitFile.word x.C) _).length
    simp only [NativeDfsLeaf.Product.pair_size,ExplicitFile.word,List.length_append,ResidueSegments.unary_length];omega
  have fieldSize:Q≤4*(n+1)*E := (FieldSize.field_bound x.r x.w).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ w)))
  have identity:E^2=4^x.r := by dsimp only [E];rw [←pow_mul,mul_comm,pow_mul];rfl
  obtain ⟨t,ct,ret⟩:=go x
  have clock : Q^2*P≤4^x.r*(B*(n+1)^b) := calc
    _ ≤ (4*(n+1)*E)^2*P := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left fieldSize 2)
    _ = 4^x.r*(16*(n+1)^2*P) := by rw [Nat.mul_pow,identity];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (bill n)
  have space : Q*P≤E*(B*(n+1)^b) := calc
    _ ≤ (4*(n+1)*E)*P := Nat.mul_le_mul_right _ fieldSize
    _ = E*(4*(n+1)*P) := by ring
    _ ≤ E*(16*(n+1)^2*P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by nlinarith : 4*(n+1)≤16*(n+1)^2))
    _ ≤ _ := Nat.mul_le_mul_left _ (bill n)
  exact ⟨t,ct.trans clock,space_mono ret space⟩

theorem bare {out : Ranked.Job→Word}
    (run_ : ScaledRounds.Runs Ranked.src out (fun x=>4^(Ranked.r x)) (fun x=>2^(Ranked.r x))) :
    ∃M : Decider,∃o : Fin M.k,∃A e : ℕ,∀x : Ranked.Job,
      let P:=A*(Ranked.w x+(Code.write (Ranked.C x)).length+1)^e
      ∃t≤4^(Ranked.r x)*P,FileCall.Returns M o (Fields.word (Ranked.source x)) (Fields.word (out x)) t (2^(Ranked.r x)*P) := by
  obtain ⟨U,u,B,b,prepare⟩:=Bare.prepare Ranked.w Ranked.C (fun x=>tally (Ranked.r x))
  obtain ⟨D,o,A,a,work⟩:=run_
  have poly : PolyBound (fun n=>B*(2*(n+1))^b+1+A*(5*(n+1)+1)^a) := by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,bill⟩:=poly;refine ⟨call U u D,Preparation.slot u o,K,k,?_⟩;intro x
  let n:=Ranked.w x+(Code.write (Ranked.C x)).length
  let N:=n+(tally (Ranked.r x)).length
  let I:=B*(N+1)^b
  let J:=A*((Ranked.src x).length+1)^a
  let T:=4^(Ranked.r x)
  let W:=2^(Ranked.r x)
  have rank_le : Ranked.r x≤Ranked.w x := by cases x with | inl _=>exact Nat.zero_le _ | inr y=>exact y.bound
  have Nle : N+1≤2*(n+1) := by dsimp only [N,n,tally];rw [List.length_replicate];omega
  have Mle : (Ranked.src x).length≤5*(n+1) := by
    simp only [Ranked.src,NativeDfsLeaf.Product.pair_size,ExplicitFile.word,List.length_append,ResidueSegments.unary_length,tally,List.length_replicate]
    dsimp only [n];omega
  have cost:I+1+J≤K*(n+1)^k := (Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left B (Nat.pow_le_pow_left Nle b)))
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ Mle) a))).trans (bill n)
  obtain ⟨f,cf,one⟩:=prepare x;obtain ⟨j,cj,two⟩:=work x
  obtain ⟨z,cz,ret⟩:=FileCall.executed U u D o _ _ _ f j I (W*J) one two
  have clock : z≤T*(K*(n+1)^k) := calc
    _ ≤ f+1+j := cz
    _ ≤ T*(I+1)+T*J := Nat.add_le_add ((Nat.succ_le_succ cf).trans (Nat.le_mul_of_pos_left _ (by dsimp [T];positivity))) cj
    _ ≤ _ := by rw [←Nat.mul_add];exact Nat.mul_le_mul_left _ cost
  have cap : max I (W*J)≤W*(K*(n+1)^k) := max_le ((show I≤K*(n+1)^k by omega).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))
    (Nat.mul_le_mul_left _ (by omega))
  exact ⟨z,clock,space_mono ret cap⟩

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.RankedBounds
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.RankedBounds.bare

