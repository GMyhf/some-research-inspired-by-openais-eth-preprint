import Paper7.CircuitBlocksDeployedOriginal
import Paper7.ReductionSubexponential

/-! The original h+F sufficient condition is a statement about one fixed
ordinary source machine over a varying family, with the file polynomial
outside the sublinear exponent. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment
open Filter Asymptotics NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] FileCall.Returns

theorem exponent_comparison (x:Partition) (C:ℝ):
    (1+(2:ℝ)^x.height)*(2:ℝ)^(C*x.charge)≤
      2*(2:ℝ)^(max 1 C*((x.height:ℝ)+x.charge)):=by
  have big:1≤(2:ℝ)^x.height:=one_le_pow₀ (by norm_num)
  have fee:0≤x.charge:=CircuitBlocks.fee_nonneg ..
  have exponent:(x.height:ℝ)+C*x.charge≤max 1 C*((x.height:ℝ)+x.charge):=by
    have first:1*(x.height:ℝ)≤max 1 C*(x.height:ℝ):=mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)
    have second:C*x.charge≤max 1 C*x.charge:=mul_le_mul_of_nonneg_right (le_max_right ..) fee
    nlinarith only [first,second]
  calc (1+(2:ℝ)^x.height)*(2:ℝ)^(C*x.charge)
      ≤(2*(2:ℝ)^x.height)*(2:ℝ)^(C*x.charge):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
       _=2*(2:ℝ)^((x.height:ℝ)+C*x.charge):=by
         rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast];ring
       _≤2*(2:ℝ)^(max 1 C*((x.height:ℝ)+x.charge)):=mul_le_mul_of_nonneg_left
         (Real.rpow_le_rpow_of_exponent_le (by norm_num) exponent) (by norm_num)

theorem sublinear_family:
    ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀X:ℕ→Partition,
      ((fun n=>((X n).height:ℝ)+(X n).charge) =o[atTop] (fun n:ℕ=>(n:ℝ)))→
      ∃g:ℕ→ℝ,(g =o[atTop] (fun n:ℕ=>(n:ℝ))) ∧ ∀n,
        let P:=A*((X n).main+1)^e
        ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(2:ℝ)^(g n) ∧
          FileCall.Returns D o (Fields.word (X n).original) (Fields.word (X n).outputFile) t P:=by
  obtain ⟨D,o,A,e,C,_,solve⟩:=original
  refine ⟨D,o,2*A,e,?_⟩
  intro X small
  let g:=fun n=>max 1 C*(((X n).height:ℝ)+(X n).charge)
  refine ⟨g,small.const_mul_left (max 1 C),?_⟩
  intro n
  obtain ⟨t,ht,done⟩:=solve (X n)
  have grow:A*((X n).main+1)^e≤(2*A)*((X n).main+1)^e:=Nat.mul_le_mul_right _ (by omega)
  refine ⟨t,ht.trans ?_,space_mono done grow⟩
  calc ((A*((X n).main+1)^e:ℕ):ℝ)*(1+(2:ℝ)^(X n).height)*(2:ℝ)^(C*(X n).charge)
      =((A*((X n).main+1)^e:ℕ):ℝ)*((1+(2:ℝ)^(X n).height)*(2:ℝ)^(C*(X n).charge)):=by ring
       _≤((A*((X n).main+1)^e:ℕ):ℝ)*(2*(2:ℝ)^(g n)):=
         mul_le_mul_of_nonneg_left (exponent_comparison (X n) C) (Nat.cast_nonneg _)
       _=(((2*A)*((X n).main+1)^e:ℕ):ℝ)*(2:ℝ)^(g n):=by push_cast;ring

end Paper7.CircuitBlocks.Boundary.Deployment
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.sublinear_family
