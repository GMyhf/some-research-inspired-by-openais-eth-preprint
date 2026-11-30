import Paper7.MainUniformSparseScale
import Paper7.MainUniformSparseCompiler

/-! Original MAIN uniformity. One fixed deterministic ordinary transducer
for each fixed clause width reads the ragged marked clause file and
prints the complete addressed DAG under the optimized source exponent. -/
noncomputable section
namespace Paper7.MainUniform.SparseJet
open SparseRaw MainSparse ScheduledLeaf Filter
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Topology

theorem Job.price (k a d:ℕ) (k2:2≤k):∃K e C:ℕ,∀ᶠ n:ℕ in atTop,∀p:Job k,p.n=n→
    ((a*(p.scale+1)^d:ℕ):ℝ)≤K*(n+p.input.c+1:ℕ)^e*Real.exp (C*exponent k n):=by
  obtain ⟨D,j,length_⟩:=CnfSource.Input.fileSize
  let pre:=fun x:ℕ=>D*(x+k+1)^j+2*x^4+2
  have poly:PolyBound (fun x=>a*(pre x)^d):=by
    dsimp only [pre];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,e,poly_⟩:=poly
  refine ⟨K,e,d*factor k,?_⟩
  filter_upwards [two_bills k (Nat.zero_lt_two.trans_le k2)] with n costs
  intro p pn;obtain ⟨out,walk⟩:=costs p.toOriginal pn
  let x:=n+p.input.c;let z:=Real.exp (factor k*exponent k n)
  have zpos:1≤z:=Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (exp_nonneg _ _))
  have cs:p.input.extent=x+k:=by change p.n+p.input.c+p.input.k=x+k;rw [pn,p.fixed]
  have raw:((p.source.length:ℕ):ℝ)≤((D*(x+k+1)^j:ℕ):ℝ):=by
    have f:=length_ p.input;rw [cs] at f;exact_mod_cast f
  have fit:((2*n^4:ℕ):ℝ)≤((2*x^4:ℕ):ℝ):=by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (show n≤x from Nat.le_add_right ..) 4)
  have workcap:=walk.trans (mul_le_mul_of_nonneg_right fit (Real.exp_pos _).le)
  have pay:((p.scale+1:ℕ):ℝ)≤(pre x:ℝ)*z:=by
    have f:=raw.trans (le_mul_of_one_le_right (by positivity) zpos)
    unfold Job.scale Original.outerBill pre
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    rw [add_mul,add_mul]
    change ((p.source.length:ℕ):ℝ)+p.power+(work (N p.toOriginal):ℝ)+1≤_
    change (p.power:ℝ)≤z at out
    change (work (N p.toOriginal):ℝ)≤((2*x^4:ℕ):ℝ)*z at workcap
    linarith only [f,out,workcap,zpos]
  have raise:=pow_le_pow_left₀ (by positivity) pay d
  have bound:((a*(pre x)^d:ℕ):ℝ)≤K*(x+1:ℕ)^e:=by exact_mod_cast poly_ x
  calc ((a*(p.scale+1)^d:ℕ):ℝ)≤(a:ℝ)*((pre x:ℝ)*z)^d:=by push_cast at raise ⊢;exact mul_le_mul_of_nonneg_left raise (by positivity)
       _=((a*(pre x)^d:ℕ):ℝ)*Real.exp ((d*factor k:ℕ)*exponent k n):=by
         rw [mul_pow,←mul_assoc];push_cast
         rw [show z^d=Real.exp ((d:ℝ)*((factor k:ℝ)*exponent k n)) from (Real.exp_nat_mul ..).symm];ring
       _≤_:=mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le

theorem original (k:ℕ) (k2:2≤k):∃D:Decider,∃o:Fin D.k,∃K e C:ℕ,∀ᶠ n:ℕ in atTop,∀p:CnfSource.Input,p.n=n→p.k=k→
    ∃j:Job k,j.input=p ∧ let budget:ℝ:=K*(n+p.c+1:ℕ)^e*Real.exp (C*exponent k n)
    ∃t W:ℕ,FileCall.Returns D o (Fields.word p.file) (Fields.word j.output) t W ∧ (t:ℝ)≤budget ∧ (W:ℝ)≤budget ∧
      (j.rows_.length:ℝ)≤budget ∧ j.Correct:=by
  obtain ⟨D,o,a,d,run⟩:=Job.clock k2
  obtain ⟨K,e,C,paid⟩:=Job.price k a d k2
  obtain ⟨cut,ready⟩:=eventually_atTop.mp ScheduledLeaf.eventual
  refine ⟨D,o,K,e,C,?_⟩
  filter_upwards [paid,eventually_ge_atTop cut,eventually_ge_atTop 1,clog_atTop.eventually (eventually_ge_atTop 1)] with n cost enough np lp
  intro p pn fixed
  let raw:Original k:=⟨p,fixed,pn ▸ np,pn ▸ lp⟩
  have ge:= (sizes raw).1;change p.n≤N raw at ge
  let j:Job k:=⟨raw,k2,ready _ (enough.trans (pn ▸ ge))⟩
  obtain ⟨t,ht,ret,gates,correct⟩:=run j;have h:=cost j pn
  refine ⟨j,rfl,t,a*(j.scale+1)^d,ret,?_,h,?_,correct⟩
  · exact (by exact_mod_cast ht : (t:ℝ)≤(a*(j.scale+1)^d:ℕ)).trans h
  · exact (by exact_mod_cast gates : (j.rows_.length:ℝ)≤(a*(j.scale+1)^d:ℕ)).trans h
end Paper7.MainUniform.SparseJet
#print axioms Paper7.MainUniform.SparseJet.original
