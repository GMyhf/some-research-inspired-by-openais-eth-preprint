import Paper7.CircuitBlocksSparseCSPOriginal

/-! The two advertised width regimes are consequences for the very same
ordinary counting machine, with the source size kept outside the exponent. -/
noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP
open Filter Asymptotics NativeDfsControl CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] FileCall.Returns

theorem logarithmic_width (L:Decider) (l:Fin L.k) (density:ℝ) (hd:0≤density):
    ∃D:Decider,∃o:Fin D.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧ ∀(p:Problem) (k T W:ℕ),
      4≤p.x.w→(k:ℝ)≤(p.x.w:ℝ)/Real.logb 2 p.x.w→(p.x.I:ℝ)≤density*p.x.w→
      (∀j,(p.x.scope j).length≤k)→Evaluates p L l T W→
      let P:=A*(p.size+1)^e
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*((p.x.w:ℝ)/Real.sqrt (Real.logb 2 (Real.logb 2 p.x.w)))) ∧
        FileCall.Returns D o (Fields.word p.source) (Fields.word p.output) t (P+c*W) := by
  obtain ⟨D,o,A,e,c,C,C0,go⟩:=original L l density hd
  refine ⟨D,o,A,e,c,C,C0,?_⟩
  intro p k T W large kw sparse widths eval_
  obtain ⟨t,ht,end_⟩:=go p k T W (by omega) sparse widths eval_
  exact ⟨t,ht.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (log_width large kw) C0)) (by positivity)),end_⟩

theorem sublinear_family (L:Decider) (l:Fin L.k) (density:ℝ) (hd:0≤density) :
    ∃D:Decider,∃o:Fin D.k,∃A e c:ℕ,∀(X:ℕ→Problem) (k T W:ℕ→ℕ) (h:ℕ→ℝ) (Q d:ℕ),
    (∀n,(X n).x.w=n)→ (∀n,((X n).x.I:ℝ)≤density*n)→(∀n j,((X n).x.scope j).length≤k n)→
    ((fun n=>(k n:ℝ)) =o[atTop] (fun n=>(n:ℝ)))→ (h =o[atTop] (fun n:ℕ=>(n:ℝ)))→
    (∀n,1+(T n:ℝ)≤(Q*((X n).size+1)^d:ℕ)*(2:ℝ)^(h n))→ (∀n,Evaluates (X n) L l (T n) (W n))→
    ∃g:ℕ→ℝ,(g =o[atTop] (fun n:ℕ=>(n:ℝ))) ∧ ∀n,2≤n→
      let P:=A*((X n).size+1)^e
      ∃t:ℕ,(t:ℝ)≤((A*Q)*((X n).size+1)^(e+d):ℕ)*(2:ℝ)^(g n) ∧
        FileCall.Returns D o (Fields.word (X n).source) (Fields.word (X n).output) t (P+c*W n) := by
  obtain ⟨D,o,A,e,c,C,_,go⟩:=original L l density hd
  refine ⟨D,o,A,e,c,?_⟩
  intro X k T W h Q d nvar sparse widths narrow localSize localTime eval_
  let g:=fun n=>h n+C*rate n (max 1 (k n:ℝ))
  refine ⟨g,combined_sublinear k h C narrow localSize,?_⟩
  intro n high
  obtain ⟨t,ht,ok⟩:=go (X n) (k n) (T n) (W n) (by rw [nvar n];exact high) (by rw [nvar n];exact sparse n) (widths n) (eval_ n)
  rw [nvar n] at ht
  refine ⟨t,ht.trans ?_,ok⟩
  let U:=(X n).size+1
  let H:=C*rate n (max 1 (k n:ℝ))
  have cost:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (localTime n) (Nat.cast_nonneg (A*U^e))) (by positivity : (0:ℝ)≤(2:ℝ)^H)
  apply cost.trans_eq
  change ((A*U^e:ℕ):ℝ)*(((Q*U^d:ℕ):ℝ)*(2:ℝ)^h n)*(2:ℝ)^H=(((A*Q)*U^(e+d):ℕ):ℝ)*(2:ℝ)^(h n+H)
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),pow_add]
  push_cast;ring

end Paper7.CircuitBlocks.SparseCSP
#print axioms Paper7.CircuitBlocks.SparseCSP.sublinear_family
#print axioms Paper7.CircuitBlocks.SparseCSP.logarithmic_width
