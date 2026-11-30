import Paper7.CircuitBlocksSupportDecision

/-! S1 for support decisions: actual local existence programs, one D2
computation on the original graph, and a physical nonzero scan. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment.Support
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.Storage
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Files.Prints FileCall.Returns

theorem decision_correct (x:Given):decision x=
    [decide (∃b:Fin x.p.w→Bool,x.p.P.run (TruthCNF.Gate.value b) x.p.output=true)]:=by
  unfold decision
  apply congrArg (fun b:Bool=>[b])
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact satisfiable x

theorem decide_original (L:Decider) (l:Fin L.k):
    ∃D:Decider,∃o:Fin D.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
    ∀(x:Given) (T:Fin (x.p.L+x.p.R)→ℕ) (W:ℕ),Correct L l x T W→
    let P:=A*(x.main+1)^e
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(worst T:ℝ))*(2:ℝ)^(C*x.p.charge) ∧
      FileCall.Returns D o (Fields.word x.source) (Fields.word (decision x)) t (P+c*W):=by
  obtain ⟨V,v,G,g,c,C,C0,run⟩:=original L l
  let returned:=fun x:Given=>pair (outputFile x) x.source
  have post:Prints returned decision:=(copy returned).first.then_ reader
  obtain ⟨D,o,K,k,finish⟩:=callback (copy source) post V v
  have src:Small Hybrid.Given.main (fun x=>x.source.length):=⟨26,2,original_length⟩
  let core:=fun x:Given=>G*(x.main+1)^g
  let tail:=fun x:Given=>K*(x.source.length+(outputFile x).length+1)^k
  have cb:Small Hybrid.Given.main core:=(Small.same Hybrid.Given.main).polynomial G g
  have tb:Small Hybrid.Given.main tail:=(src.add answer_size).polynomial K k
  obtain ⟨A,e,pay⟩:=tb.add cb
  refine ⟨D,o,A,e,c,C,C0,?_⟩
  intro x T W valid
  let P:=A*(x.main+1)^e
  let F:ℝ:=(2:ℝ)^(C*x.p.charge)
  let factor:ℝ:=(1+(worst T:ℝ))*F
  obtain ⟨t,ht,done⟩:=run x T W valid
  obtain ⟨u,hu,got⟩:=finish x t (core x+c*W) done
  have budget_:tail x+core x≤P:=pay x
  have F1:1≤F:=Real.one_le_rpow (by norm_num) (mul_nonneg C0 (CircuitBlocks.fee_nonneg ..))
  have factor1:1≤factor:=
    (le_add_of_nonneg_right (Nat.cast_nonneg (worst T))).trans
      (le_mul_of_one_le_right (by positivity:0≤1+(worst T:ℝ)) F1)
  have time:(u:ℝ)≤(P:ℝ)*factor:=calc
    (u:ℝ)≤(tail x:ℝ)+(t:ℝ):=by exact_mod_cast hu
    _≤(tail x:ℝ)*factor+(core x:ℝ)*factor:=add_le_add
      (le_mul_of_one_le_right (Nat.cast_nonneg _) factor1) (by simpa only [factor,mul_assoc] using ht)
    _=((tail x+core x:ℕ):ℝ)*factor:=by push_cast;ring
    _≤(P:ℝ)*factor:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr budget_) (by linarith)
  refine ⟨u,by simpa only [factor,mul_assoc] using time,space_mono got ?_⟩
  change tail x+(core x+c*W)≤P+c*W
  omega

theorem generated_decision (Q:Decider) (q:Fin Q.k) (L:Decider) (l:Fin L.k):
    ∃D:Decider,∃o:Fin D.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
    ∀(x:Given) (T:Fin (x.p.L+x.p.R)→ℕ) (W:ℕ) (raw:Input) (K W₀:ℕ),
      Correct L l x T W→FileCall.Returns Q q raw (Fields.word x.source) K W₀→
      let P:=A*(x.main+1)^e
      ∃t:ℕ,(t:ℝ)≤K+1+(P:ℝ)*(1+(worst T:ℝ))*(2:ℝ)^(C*x.p.charge) ∧
        FileCall.Returns D o raw (Fields.word (decision x)) t (max W₀ (P+c*W)):=by
  obtain ⟨V,v,A,e,c,C,C0,solve⟩:=decide_original L l
  refine ⟨call Q q V,Preparation.slot q v,A,e,c,C,C0,?_⟩
  intro x T W raw K W₀ valid created
  obtain ⟨t,ht,done⟩:=solve x T W valid
  obtain ⟨u,hu,got⟩:=FileCall.executed Q q V v _ _ _ _ _ _ _ created done
  exact ⟨u,(by exact_mod_cast hu:(u:ℝ)≤K+1+t)|>.trans (add_le_add_left ht _),got⟩

end Paper7.CircuitBlocks.Boundary.Deployment.Support
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Support.decide_original
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Support.generated_decision
