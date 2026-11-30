import Paper7.CircuitBlocksSupportEntries

/-! The S1 support theorem uses actual existence evaluators for every port word. Its genuine worst vertex time enters once; source
generation is additive and local work space is additive at every clock. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment.Support
open Monomial Monomial.SourceGraph NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] NativeNetwork.contraction NativeIntegerMonomial.contraction FileCall.Returns Files.Prints

theorem original (L:Decider) (l:Fin L.k):
    ∃D:Decider,∃o:Fin D.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
    ∀(x:Given) (T:Fin (x.p.L+x.p.R)→ℕ) (W:ℕ),Correct L l x T W→
    let P:=A*(x.main+1)^e
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(worst T:ℝ))*(2:ℝ)^(C*x.p.charge) ∧
      FileCall.Returns D o (Fields.word x.source) (Fields.word (outputFile x)) t (P+c*W):=by
  obtain ⟨V,r,G,g,c,C,hC,contract⟩:=signed_clock timed_roots L l
  obtain ⟨D,o,K,k,start⟩:=forward full_request V r
  obtain ⟨B,b,size_⟩:=source_size
  let size:=fun n:ℕ=>B*(n+1)^b
  let front:=fun n:ℕ=>K*(size n+1)^k
  let core:=fun n:ℕ=>G*(size n+2+1)^g
  have fee:PolyBound (fun n=>front n+1+core n):=by
    dsimp only [front,core,size]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee
  refine ⟨D,o,A,e,c,C,hC,?_⟩
  intro x T W local_
  have bound:(NativeNetwork.contraction (network x.p.data (entries (sign x) (magnitude x)))).natAbs≤2^(budget x):=by
    rw [Support.contract]
    exact (count_bound x).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  obtain ⟨t,ht,run_⟩:=contract (budget x) x.p.data x.source (sign x) (magnitude x)
    2 (worst T) W bound (fun q _ hp _=>all_entries L l x T W local_ q hp)
  rw [Support.contract] at run_
  have typed:FileCall.Returns V r (Fields.word (request x)) (Fields.word (outputFile x)) t
    (G*((request x).length+2+1)^g+c*W):=run_
  obtain ⟨u,hu,done_⟩:=start x (Fields.word (outputFile x)) t _ typed
  let n:=x.main
  let prep:=K*(x.source.length+1)^k
  let inner:=G*((request x).length+2+1)^g
  let P:=A*(n+1)^e
  let F:ℝ:=(2:ℝ)^(C*x.p.charge)
  let factor:ℝ:=(1+(worst T:ℝ))*F
  have sb:x.source.length+(request x).length≤size n:=size_ x
  have fc:prep≤front n:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) k)
  have ic:inner≤core n:=Nat.mul_le_mul_left G (Nat.pow_le_pow_left (by omega) g)
  have priced:front n+1+core n≤P:=pay n
  have work:prep+1+inner≤P:=by omega
  have space_:max prep (inner+c*W)≤P+c*W:=by omega
  have F1:1≤F:=Real.one_le_rpow (by norm_num) (mul_nonneg hC (CircuitBlocks.fee_nonneg ..))
  have factor1:1≤factor:=by
    have positive:(0:ℝ)≤1+(worst T:ℝ):=by positivity
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_mul_of_one_le_right positive F1)
  have actual:(t:ℝ)≤(inner:ℝ)*factor:=by simpa only [factor,mul_assoc] using ht
  have clk:(u:ℝ)≤((prep+1:ℕ):ℝ)+(t:ℝ):=by exact_mod_cast hu
  have cost:(u:ℝ)≤(P:ℝ)*factor:=calc
    (u:ℝ)≤((prep+1:ℕ):ℝ)+(t:ℝ):=clk
    _≤((prep+1:ℕ):ℝ)*factor+(inner:ℝ)*factor:=
      add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) factor1) actual
    _=((prep+1+inner:ℕ):ℝ)*factor:=by push_cast;ring
    _≤(P:ℝ)*factor:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr work) (by linarith)
  exact ⟨u,by simpa only [factor,mul_assoc] using cost,space_mono done_ space_⟩

theorem charged_generation (Q:Decider) (q:Fin Q.k) (L:Decider) (l:Fin L.k):
    ∃D:Decider,∃o:Fin D.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
    ∀(x:Given) (T:Fin (x.p.L+x.p.R)→ℕ) (W:ℕ) (raw:Input) (K W₀:ℕ),
      Correct L l x T W→FileCall.Returns Q q raw (Fields.word x.source) K W₀→
      let P:=A*(x.main+1)^e
      ∃t:ℕ,(t:ℝ)≤K+1+(P:ℝ)*(1+(worst T:ℝ))*(2:ℝ)^(C*x.p.charge) ∧
        FileCall.Returns D o raw (Fields.word (outputFile x)) t (max W₀ (P+c*W)):=by
  obtain ⟨V,v,A,e,c,C,hC,count⟩:=original L l
  refine ⟨call Q q V,Preparation.slot q v,A,e,c,C,hC,?_⟩
  intro x T W raw K W₀ local_ created
  obtain ⟨t,ht,done_⟩:=count x T W local_
  obtain ⟨u,hu,ran⟩:=FileCall.executed Q q V v _ _ _ _ _ _ _ created done_
  exact ⟨u,(by exact_mod_cast hu:(u:ℝ)≤K+1+t)|>.trans (add_le_add_left ht _),ran⟩

end Paper7.CircuitBlocks.Boundary.Deployment.Support
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Support.original
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Support.charged_generation
