import Paper7.NativeRationalD2Original
import Paper7.NativeRationalD2Prepare

/-! The unknown-height machine starts on the graph, per-vertex bounds,
and archive alone. It calls the known-height ordinary machine on the
height it actually computed. Both use identical source local requests. -/
noncomputable section
namespace Paper7.NativeRationalD2
open NativeDfsActive.Storage NativeDfsControl NativeDfsControl.Files
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] FileCall.Returns NativeNetwork.contraction NativeIntegerMonomial.contraction

theorem same_original (p:Problem) (σ:Fin p.x.g.E→Bool) (i:Fin p.x.count):
    (atPort p.automatic σ i).request=(atPort p σ i).request ∧ (atPort p.automatic σ i).response=(atPort p σ i).response:=
  ⟨rfl,rfl⟩

theorem unknown_scaled (L:Decider) (l:Fin L.k):
    ∃D:Decider,∃o:Fin D.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
      ∀(p:Problem) (T W:ℕ),Correct L l p T W→
        let P:=A*(p.x.expScale+1)^e
        ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee p.x.g.E (degree p.x.g)) ∧
          FileCall.Returns D o (Fields.word p.x.base) (Fields.word p.automatic.output) t (P+c*W) ∧
          0<p.automatic.result.2*2^p.x.H ∧ (p.automatic.result.1:ℚ)/(p.automatic.result.2*2^p.x.H:ℕ)=p.Z:=by
  obtain ⟨H,h,K,k,prep⟩:=automatic_preparation
  obtain ⟨Z,z,B,b,c,C,hC,main⟩:=original_exact L l
  have poly:PolyBound (fun n=>K*(n+1)^k+1+B*(13*n+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,bound⟩:=poly
  refine ⟨call H h Z,Preparation.slot h z,A,e,c,C,hC,?_⟩
  intro p T W valid
  have same:Correct L l p.automatic T W:=valid
  obtain ⟨s,hs,create⟩:=prep p.x
  obtain ⟨height1,height2⟩:=auto_height p
  obtain ⟨u,hu,finish,positive,exact_⟩:=main p.automatic T W same height1 height2
  let S:=p.x.expScale;let first:=K*(S+1)^k;let next:=B*(p.automatic.x.main+1)^b;let P:=A*(S+1)^e
  obtain ⟨t,cost,done⟩:=FileCall.executed H h Z z _ _ _ s u first (next+c*W) create finish
  have scales:=scaled_bounds p.x
  have arg:p.automatic.x.main≤13*S:=by change p.x.automatic+p.x.coreSize≤13*p.x.expScale;omega
  have num:next≤B*(13*S+1)^b:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right arg 1) _)
  have both:first+1+next≤P:=(Nat.add_le_add_left num _).trans (bound S)
  let F:ℝ:=(2:ℝ)^(C*CircuitBlocks.fee p.x.g.E (degree p.x.g))
  let factor:ℝ:=(1+(T:ℝ))*F
  have F1:1≤F:=Real.one_le_rpow (by norm_num) (mul_nonneg hC (CircuitBlocks.fee_nonneg ..))
  have factor1:1≤factor:=(le_add_of_nonneg_right (Nat.cast_nonneg T)).trans (le_mul_of_one_le_right (by positivity) F1)
  have run_:(u:ℝ)≤(next:ℝ)*factor:=by simpa only [factor,F,mul_assoc] using hu
  have linear:(t:ℝ)≤(first+1:ℕ)+u:=by exact_mod_cast (cost.trans (Nat.add_le_add_right (Nat.add_le_add_right hs 1) u))
  have time:(t:ℝ)≤(P:ℝ)*factor:=calc
    _≤(first+1:ℕ)+(u:ℝ):=linear
    _≤((first+1:ℕ):ℝ)*factor+(next:ℝ)*factor:=add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) factor1) run_
    _=((first+1+next:ℕ):ℝ)*factor:=by push_cast;ring
    _≤(P:ℝ)*factor:=mul_le_mul_of_nonneg_right (by exact_mod_cast both) (by linarith)
  have space:max first (next+c*W)≤P+c*W:=by omega
  exact ⟨t,by simpa only [factor,F,mul_assoc] using time,space_mono done space,positive,exact_⟩

end Paper7.NativeRationalD2
#print axioms Paper7.NativeRationalD2.unknown_scaled
