import Paper7.NormalBarrierSparseWalshCITapeSourceRate

/-! For every fixed positive alpha the entire ordinary measurement
machine, including the cost of reading its binary sparsity cap, meets
the original near-linear sparsity rate. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open CircuitLanguages NativeDfsControl ReductionLanguages

theorem original_clock (α:ℝ) (pos:0<α) : ∃t:ℕ,0<t ∧ ∀A e:ℕ,∃K:ℝ,0<K ∧ ∃d:ℕ,
    ∀p:Origin,0<p.s → (2^(p.B t)*(A*(p.source.length+1)^e):ℕ)≤
      K*(p.s:ℝ)^(1+α)*(Work.sourceSize p.n p.c.gates:ℝ)^d := by
  let δ:=α/2
  have dp:0<δ:=by dsimp [δ];linarith
  obtain ⟨t,tp,F,fp,b,rate⟩:=short_bins δ dp
  refine ⟨t,tp,?_⟩;intro A e
  obtain ⟨G,gp,logs⟩:=cap_growth δ dp e
  refine ⟨F*((A:ℝ)+1)*(16:ℝ)^e*G,by positivity,b+2*e,?_⟩
  intro p sp
  let P:=Work.sourceSize p.n p.c.gates
  let n:=p.source.length
  have raw: ((n:ℝ)+1)^e≤(16:ℝ)^e*(P:ℝ)^(2*e)*((p.s.log2:ℝ)+4)^e:=by
    have ub:=Nat.pow_le_pow_left (original_size p) e
    rw [mul_pow,mul_pow,←pow_mul] at ub;exact_mod_cast ub
  have grow:=logs p.s sp
  have tail_: ((n:ℝ)+1)^e≤(16:ℝ)^e*(P:ℝ)^(2*e)*(G*(p.s:ℝ)^δ):=
    raw.trans (mul_le_mul_of_nonneg_left grow (by positivity))
  let R:ℝ:=(16:ℝ)^e*(P:ℝ)^(2*e)*(G*(p.s:ℝ)^δ)
  have rpos:0≤R:=by dsimp [R];positivity
  have sc:=rate p sp
  have factor:(A:ℝ)*((n:ℝ)+1)^e≤((A:ℝ)+1)*R:=mul_le_mul (by linarith) tail_ (by positivity) (by positivity)
  have total:=mul_le_mul sc factor (by positivity) (by positivity)
  have exps:(p.s:ℝ)^(1+δ)*(p.s:ℝ)^δ=(p.s:ℝ)^(1+α):=by
    rw [←Real.rpow_add (by exact_mod_cast sp),show 1+δ+δ=1+α by dsimp [δ];ring]
  change ((2^(p.B t)*(A*(n+1)^e):ℕ):ℝ)≤F*((A:ℝ)+1)*(16:ℝ)^e*G*(p.s:ℝ)^(1+α)*(P:ℝ)^(b+2*e)
  push_cast
  apply total.trans_eq
  dsimp only [R]
  rw [pow_add,←exps];ring

theorem fast_measurements (α:ℝ) (pos:0<α) : ∃t:ℕ,0<t ∧ ∃D:Decider,∃o:Fin D.k,∃K:ℝ,0<K ∧ ∃e:ℕ,
    ∀p:Origin,0<p.s → ∃j:ℕ,(j:ℝ)≤K*(p.s:ℝ)^(1+α)*(Work.sourceSize p.n p.c.gates:ℝ)^e ∧
      FileCall.Returns D o (Fields.word p.source) (Fields.word (p.spectra t)) j j := by
  obtain ⟨t,tp,pay⟩:=original_clock α pos
  obtain ⟨D,o,A,a,front⟩:=spectra_from_source t tp
  obtain ⟨K,kp,e,total⟩:=pay A a
  refine ⟨t,tp,D,o,K,kp,e,?_⟩;intro p sp
  obtain ⟨j,clock,done_⟩:=front p
  exact ⟨j,(by exact_mod_cast clock : (j:ℝ)≤(2^(p.B t)*(A*(p.source.length+1)^a):ℕ)).trans (total p sp),
    FileCall.from_clock _ _ _ _ _ ⟨done_.1,done_.2.1,done_.2.2.1⟩⟩

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.fast_measurements

