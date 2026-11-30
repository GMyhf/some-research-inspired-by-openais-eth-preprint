import Paper7.MainUniformPhysicalCompiler
import Paper7.MainScalarScale

/-! From an arbitrary ragged marked k-CNF of fixed density, one physical
deterministic ordinary machine achieves MAIN's improved exponent. -/
noncomputable section
namespace Paper7.MainUniform.CnfSource
open ScheduledLeaf NativeDfsControl NativeDfsControl.Files MainSparse Filter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Topology

theorem relative_rate (n N H:ℕ) (log:2≤Nat.clog 2 n) (lo:n≤N) (sq:N≤n^2) (raw:N≤H*n):
    costRate N≤4*(H:ℝ)*costRate n:=by
  let L:=Nat.clog 2 n;let M:=Nat.clog 2 N;let v:=Nat.clog 2 L;let u:=Nat.clog 2 M
  have rel:=relative_logs n N lo sq
  have vp:0<v:=Nat.clog_pos (by decide) log
  have up:u≤2*v:=by have h:u≤v+1:=rel.2;omega
  have logpos:(0:ℝ)<L:=by exact_mod_cast (show 0<L from Nat.zero_lt_of_lt log)
  have root:=Real.sqrt_pos.mpr logpos
  have roots:Real.sqrt L≤Real.sqrt M:=Real.sqrt_le_sqrt (by exact_mod_cast rel.1)
  have a:(N:ℝ)≤H*n:=by exact_mod_cast raw
  have b:(u:ℝ)^2≤(2*(v:ℝ))^2:=by exact_mod_cast Nat.pow_le_pow_left up 2
  have num:=mul_le_mul a b (sq_nonneg (u:ℝ)) (by positivity)
  change (N:ℝ)*u^2/Real.sqrt M≤4*(H:ℝ)*((n:ℝ)*v^2/Real.sqrt L)
  calc _≤((H:ℝ)*n*(2*(v:ℝ))^2)/Real.sqrt M:=div_le_div_of_nonneg_right num (Real.sqrt_nonneg _)
       _≤((H:ℝ)*n*(2*(v:ℝ))^2)/Real.sqrt L:=div_le_div_of_nonneg_left (by positivity) root roots
       _=_:=by ring

namespace Input
def stretch (k density:ℕ):ℕ:=5+13*density*k+3*density
theorem directScale (p:Input) (k density:ℕ) (fixed:p.k=k) (sparse:p.c≤density*p.n) (np:0<p.n):
    p.n≤p.physical.V ∧ p.physical.V≤stretch k density*p.n ∧ p.extent≤(1+density+k)*p.n:=by
  rw [p.physicalSize.1];have slots:=Nat.mul_le_mul_right k sparse
  have count:=Nat.mul_le_mul_left 3 sparse
  have kpay:k≤k*p.n:=Nat.le_mul_of_pos_right _ np
  unfold stretch extent;rw [fixed];refine ⟨by omega,?_,?_⟩
  · nlinarith only [slots,count,np]
  · nlinarith only [sparse,kpay]

theorem price (a d k density:ℕ):∃K e C:ℕ,∀ᶠ n:ℕ in atTop,∀p:Input,p.n=n→p.k=k→p.c≤density*n→
    ((a*(p.charged+1)^d:ℕ):ℝ)≤K*(n+1:ℕ)^e*Real.exp (C*costRate n):=by
  obtain ⟨B,b,orig⟩:=fileSize
  let H:=stretch k density
  let pre:=fun s:ℕ=>B*((1+density+k)*s+1)^b+2*(H*s)^2+1
  have poly:PolyBound (fun t=>a*(pre t)^d):=by
    dsimp only [pre];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,e,sz⟩:=poly
  obtain ⟨N0,workall⟩:=eventually_atTop.mp work_eventually
  refine ⟨K,e,d*(20000*4*H),?_⟩
  filter_upwards [eventually_ge_atTop N0,eventually_ge_atTop H,eventually_ge_atTop 1,clog_atTop.eventually (eventually_ge_atTop 2)] with n enough large nh log
  intro p pn fixed limit
  have span:=p.directScale k density fixed (pn ▸ limit) (pn ▸ nh)
  rw [pn] at span
  let z:=Real.exp ((20000*4*H:ℕ)*costRate n)
  have pos:1≤z:=Real.one_le_exp (by dsimp [costRate];positivity)
  have raw:((p.file.length:ℕ):ℝ)≤((B*((1+density+k)*n+1)^b:ℕ):ℝ):=by
    exact_mod_cast (orig p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right span.2.2 1) _))
  have sq:p.physical.V≤n^2:=span.2.1.trans (by rw [pow_two];exact Nat.mul_le_mul_right _ large)
  have rate:=relative_rate n p.physical.V H log span.1 sq span.2.1
  have work_:=workall p.physical.V (enough.trans span.1)
  have mult:((2*p.physical.V^2:ℕ):ℝ)≤((2*(H*n)^2:ℕ):ℝ):=by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left span.2.1 2)
  have expr:Real.exp (20000*(p.physical.V:ℝ)*(Nat.clog 2 (Nat.clog 2 p.physical.V):ℝ)^2/Real.sqrt (Nat.clog 2 p.physical.V))≤z:=by
    apply Real.exp_le_exp.mpr
    have r:=mul_le_mul_of_nonneg_left rate (by norm_num: (0:ℝ)≤20000)
    dsimp only [costRate] at r ⊢;push_cast;ring_nf at r ⊢;exact r
  have workcap:(MainSparse.work p.physical.V:ℝ)≤((2*(H*n)^2:ℕ):ℝ)*z:=by
    apply work_.trans
    apply mul_le_mul _ expr (Real.exp_pos _).le (by positivity)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using mult
  have pay:((p.charged+1:ℕ):ℝ)≤(pre n:ℝ)*z:=by
    have f:=raw.trans (le_mul_of_one_le_right (by positivity) pos)
    unfold charged pre;simp only [Nat.cast_add,Nat.cast_one];rw [add_mul,add_mul,one_mul];linarith only [f,workcap,pos]
  have raise:=pow_le_pow_left₀ (by positivity) pay d
  have mul_:((a*(pre n)^d:ℕ):ℝ)≤K*(n+1:ℕ)^e:=by exact_mod_cast sz n
  calc ((a*(p.charged+1)^d:ℕ):ℝ)≤(a:ℝ)*((pre n:ℝ)*z)^d:=by push_cast at raise ⊢;exact mul_le_mul_of_nonneg_left raise (by positivity)
       _=((a*(pre n)^d:ℕ):ℝ)*Real.exp ((d*(20000*4*H):ℕ)*costRate n):=by
         rw [mul_pow,←mul_assoc];push_cast
         rw [show z^d=Real.exp ((d:ℝ)*((20000*4*H:ℕ)*costRate n)) from (Real.exp_nat_mul ..).symm]
         push_cast;ring_nf
       _≤_:=mul_le_mul_of_nonneg_right mul_ (Real.exp_pos _).le
end Input

theorem fixed_density:∃D:Decider,∃o:Fin D.k,∀k density:ℕ,∃K e C:ℕ,∀ᶠ n:ℕ in atTop,∀p:Input,p.n=n→p.k=k→p.c≤density*n→
    ∃z:Task,z.toInput=p ∧ let budget:ℝ:=K*(n+1:ℕ)^e*Real.exp (C*costRate n)
    ∃t W:ℕ,FileCall.Returns D o (Fields.word p.file) (Fields.word z.output) t W ∧ (t:ℝ)≤budget ∧ (W:ℝ)≤budget ∧
      (z.g.leaf.program.length:ℝ)≤budget ∧ z.Correct:=by
  obtain ⟨D,o,a,d,go⟩:=Task.clock
  obtain ⟨N0,ready⟩:=eventually_atTop.mp ScheduledLeaf.eventual
  refine ⟨D,o,?_⟩;intro k density;obtain ⟨K,e,C,cost⟩:=Input.price a d k density
  refine ⟨K,e,C,?_⟩;filter_upwards [cost,eventually_ge_atTop N0] with n pay large
  intro p pn width bound
  have ge:p.n≤p.physical.V:=by rw [p.physicalSize.1];omega
  let z:Task:=⟨p,ready p.physical.V (large.trans (pn ▸ ge))⟩
  obtain ⟨t,ht,ret,gate,sound⟩:=go z;have h:=pay p pn width bound
  refine ⟨z,rfl,t,a*(p.charged+1)^d,ret,?_,h,?_,sound⟩
  · exact (by exact_mod_cast ht : (t:ℝ)≤(a*(p.charged+1)^d:ℕ)).trans h
  · exact (by exact_mod_cast gate : (z.g.leaf.program.length:ℝ)≤(a*(p.charged+1)^d:ℕ)).trans h
end Paper7.MainUniform.CnfSource
#print axioms Paper7.MainUniform.CnfSource.fixed_density
