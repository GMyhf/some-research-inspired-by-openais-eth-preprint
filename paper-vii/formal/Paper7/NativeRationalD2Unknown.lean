import Paper7.NativeRationalD2UnknownRun

/-! The dynamic output-height parameter is absorbed into the same
D2 time exponent. Space retains the exponential degree factor needed
for explicitly writing the rational output. Zero-edge graphs are included. -/
noncomputable section
namespace Paper7.NativeRationalD2
open NativeDfsControl NativeDfsControl.Files
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem degree_allowance (x:Given):(degree x.g:ℝ)≤1+5*CircuitBlocks.fee x.g.E (degree x.g):=by
  have deg:degree x.g≤max 1 x.g.E:=(room x.g).2
  by_cases empty:x.g.E=0
  · have small:degree x.g≤1:=by simpa [empty] using deg
    have z:0≤5*CircuitBlocks.fee x.g.E (degree x.g):=mul_nonneg (by norm_num) (CircuitBlocks.fee_nonneg ..)
    exact (by exact_mod_cast small : (degree x.g:ℝ)≤1).trans (by linarith)
  · have enough:degree x.g≤2*x.g.E:=by omega
    have h:=NativeRational.degree_rate _ _ enough;linarith

theorem degree_factor (x:Given) (e:ℕ) (C:ℝ):
    (2:ℝ)^(e*degree x.g)*(2:ℝ)^(C*CircuitBlocks.fee x.g.E (degree x.g))≤
    (2:ℝ)^e*(2:ℝ)^((C+5*e)*CircuitBlocks.fee x.g.E (degree x.g)):=by
  let F:=CircuitBlocks.fee x.g.E (degree x.g)
  have h:=mul_le_mul_of_nonneg_left (degree_allowance x) (Nat.cast_nonneg e:(0:ℝ)≤e)
  rw [←Real.rpow_natCast (2:ℝ) (e*degree x.g),←Real.rpow_natCast (2:ℝ) e,←Real.rpow_add (by norm_num:(0:ℝ)<2),
    ←Real.rpow_add (by norm_num:(0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast;linarith

theorem expanded (x:Given) (K e:ℕ):K*(x.expScale+1)^e≤(K*2^e)*(x.coreSize+1)^e*2^(e*degree x.g):=by
  let h:=2^(degree x.g);let b:=x.coreSize+1
  have hpos:0<h:=Nat.two_pow_pos _
  have bp:0<b:=Nat.succ_pos _
  have lb:h*b+1≤2*(h*b):=by have :=Nat.mul_pos hpos bp;omega
  have step:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left lb e)
  change K*(h*b+1)^e≤_
  apply step.trans_eq
  rw [Nat.mul_pow,Nat.mul_pow]
  have hp:h^e=2^(e*degree x.g):=by unfold h;rw [←pow_mul,Nat.mul_comm]
  rw [hp];unfold b;ring

theorem charge (t a f q b:ℕ) (T G H:ℝ) (nz:0≤T) (g0:0≤G)
    (growth:a≤f*q) (rate:(q:ℝ)*G≤(b:ℝ)*H) (time:(t:ℝ)≤(a:ℝ)*T*G):
    (t:ℝ)≤((f*b:ℕ):ℝ)*T*H:=calc
  _≤(a:ℝ)*T*G:=time
  _≤((f:ℝ)*q)*T*G:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast growth) nz) g0
  _=(f:ℝ)*T*(q*G):=by ring
  _≤(f:ℝ)*T*(b*H):=mul_le_mul_of_nonneg_left rate (mul_nonneg (Nat.cast_nonneg _) nz)
  _=((f*b:ℕ):ℝ)*T*H:=by push_cast;ring

attribute [local irreducible] FileCall.Returns NativeNetwork.contraction NativeIntegerMonomial.contraction
  Given.automatic Given.coreSize Given.expScale Problem.output

theorem unknown (L:Decider) (l:Fin L.k):
    ∃D:Decider,∃o:Fin D.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
      ∀(p:Problem) (T W:ℕ),Correct L l p T W→
        let P:=A*(p.x.coreSize+1)^e
        ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^(C*CircuitBlocks.fee p.x.g.E (degree p.x.g)) ∧
          FileCall.Returns D o (Fields.word p.x.base) (Fields.word p.automatic.output) t (P*2^(e*degree p.x.g)+c*W) ∧
          0<p.automatic.result.2*2^p.x.H ∧ (p.automatic.result.1:ℚ)/(p.automatic.result.2*2^p.x.H:ℕ)=p.Z:=by
  obtain ⟨D,o,K,e,c,C,hC,go⟩:=unknown_scaled L l
  refine ⟨D,o,(K*2^e)*2^e,e,c,C+5*e,by positivity,?_⟩
  intro p T W right
  obtain ⟨t,time,done,pos,exact_⟩:=go p T W right
  let N:=p.x.coreSize;let δ:=degree p.x.g;let F:=CircuitBlocks.fee p.x.g.E δ
  let scale:=K*(p.x.expScale+1)^e;let fixed_:=(K*2^e)*(N+1)^e;let P:=((K*2^e)*2^e)*(N+1)^e
  have eq:P=fixed_*2^e:=by unfold P fixed_;ring
  have h:scale≤fixed_*2^(e*δ):=expanded p.x K e
  have rate:(2:ℝ)^(e*δ)*(2:ℝ)^(C*F)≤(2:ℝ)^e*(2:ℝ)^((C+5*e)*F):=degree_factor p.x e C
  have natRate:((2^(e*δ):ℕ):ℝ)*(2:ℝ)^(C*F)≤((2^e:ℕ):ℝ)*(2:ℝ)^((C+5*e)*F):=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using rate
  have clk:(t:ℝ)≤(P:ℝ)*(1+(T:ℝ))*(2:ℝ)^((C+5*e)*F):=by
    rw [eq]
    exact charge t scale fixed_ (2^(e*δ)) (2^e) (1+(T:ℝ)) ((2:ℝ)^(C*F)) _ (by positivity)
      (Real.rpow_nonneg (by norm_num) _) h natRate time
  have f:fixed_≤P:=by rw [eq];exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have space:scale+c*W≤P*2^(e*δ)+c*W:=Nat.add_le_add_right (h.trans (Nat.mul_le_mul_right _ f)) _
  exact ⟨t,clk,space_mono done space,pos,exact_⟩

end Paper7.NativeRationalD2
#print axioms Paper7.NativeRationalD2.unknown
