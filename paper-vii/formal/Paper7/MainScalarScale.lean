import Paper7.MainScalarPrice

/-! Transfer the true leaf gate price from its physical size back to the
declared width of the original CNF. The optimized sparsification price
forces every leaf to have at most n^2 physical bits eventually; both
iterated ceiling logarithms and the full path-depth prefactor are tracked. -/

namespace Paper7.MainSparse
open scoped BigOperators Topology
open Filter

theorem relative_logs (n N:ℕ) (lower:n≤N) (upper:N≤n^2) :
    Nat.clog 2 n≤Nat.clog 2 N ∧ Nat.clog 2 (Nat.clog 2 N)≤Nat.clog 2 (Nat.clog 2 n)+1 := by
  let L := Nat.clog 2 n
  let ν := Nat.clog 2 L
  have a : Nat.clog 2 N≤2*L := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    apply upper.trans
    apply (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) n) 2).trans_eq
    rw [←pow_mul,Nat.mul_comm]
  have b : 2*L≤2^(ν+1) := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) L)
  exact ⟨Nat.clog_mono_right _ lower,(Nat.clog_le_iff_le_pow (by decide)).mpr (a.trans b)⟩

noncomputable def outerParameter (k n:ℕ) := optimum k (Nat.clog 2 (Nat.clog 2 n)) (Nat.clog 2 n)

theorem eventual_size_budget (k:ℕ) (kp:0<k) : ∀ᶠ n:ℕ in atTop,
    124*(leafOccurrence k (outerParameter k n)+1)≤n := by
  let H := varConstant k
  filter_upwards [clog_atTop.eventually (clog_power_eventually 1 ((k+1)*2)),
    clog_atTop.eventually (eventually_ge_atTop 2),clog_power_eventually (124*H^2) 1] with n start size price
  let L := Nat.clog 2 n
  let ν := Nat.clog 2 L
  let t := outerParameter k n
  let B := leafOccurrence k t
  have vp : 0<ν := Nat.clog_pos (by decide) size
  have good : tradeoff k ν 0≤L := by simpa [tradeoff,ν,L,pow_mul] using start
  have cap := leaf_price k ν L kp vp good le_rfl
  have bp : B+1≤2^t*(B+1)*ν^2 := by
    have tw := Nat.one_le_pow t 2 (by decide)
    have v := Nat.one_le_pow 2 ν vp
    exact (by simpa using Nat.mul_le_mul_right (B+1) tw : B+1≤2^t*(B+1)).trans
      (by simpa using Nat.mul_le_mul_left (2^t*(B+1)) v)
  have square := Nat.le_self_pow (by decide : 2≠0) (2^t*(B+1)*ν^2)
  have lin : B+1≤H^2*L := bp.trans (square.trans cap)
  apply (Nat.mul_le_mul_left 124 lin).trans
  simpa only [Nat.pow_one,Nat.mul_assoc] using price

theorem depth_polynomial (k M n:ℕ) (np:0<n) (mn:M≤n) : depthConstant k M≤4*k*(3*n)^k := by
  have per (i:ℕ) (hi:i∈Finset.range (k-1)) : (3*M)^i≤(3*n)^k :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 mn) i).trans (Nat.pow_le_pow_right (by positivity)
       (by have h := Finset.mem_range.mp hi; omega))
  have all := Finset.sum_le_sum (s := Finset.range (k-1)) (fun i hi => per i hi)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at all
  apply (Nat.mul_le_mul_left 4 (all.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..)))).trans_eq
  ring

theorem param_le_occ (k t:ℕ) (k2:2≤k) : parameter k t≤leafOccurrence k t := by
  have x := Nat.le_self_pow (by omega : k-1≠0) (parameter k t)
  change _≤4*(parameter k t)^(k-1)
  omega

theorem initial_physical {V:Type} [Fintype V] [DecidableEq V] (F:DefinitionalCNF.CNF V) (k:ℕ)
    (kp:0<k) (width:∀c∈F,c.length≤k) (t:ℕ) (G:Form V)
    (mem:G∈(sparsify (fromList F) k (parameter k t)).leaves) (n:ℕ) (card:Fintype.card V=n)
    (np:0<n) (lim:124*(leafOccurrence k t+1)≤n) :
    n≤physical G ∧ physical G≤124*(leafOccurrence k t+1)*n ∧ physical G≤n^2 := by
  let B := leafOccurrence k t
  have each := sparsify_leaf (fromList F) k (parameter k t) (parameter_test k t).1 kp (input_width F k width) G mem
  have sz := leaf_size G B each
  rw [card] at sz
  have pay : (80*B+1)*n+43≤124*(B+1)*n := by nlinarith only [np,Nat.zero_le (B*n)]
  have upper := sz.trans pay
  exact ⟨card ▸ physical_ge G,upper,upper.trans ((Nat.mul_le_mul_right n lim).trans_eq (by ring))⟩

theorem physical_price (n N B:ℕ) (np:2≤Nat.clog 2 n) (lo:n≤N) (hi:N≤n^2) (raw:N≤124*(B+1)*n) :
    let L := Nat.clog 2 n
    let ν := Nat.clog 2 L
    20000*(N+1:ℝ)^6*Real.exp (20000*(N:ℝ)*(Nat.clog 2 (Nat.clog 2 N):ℝ)^2/Real.sqrt (Nat.clog 2 N))
      ≤20000*((n:ℝ)^2+1)^6*Real.exp (9920000*(n:ℝ)*(B+1:ℝ)*(ν:ℝ)^2/Real.sqrt L) := by
  let L := Nat.clog 2 n
  let M := Nat.clog 2 N
  let ν := Nat.clog 2 L
  let u := Nat.clog 2 M
  have rel := relative_logs n N lo hi
  have v := Nat.clog_pos (by decide : 1<2) np
  have c : u≤2*ν := by have hh : u≤ν+1 := rel.2; change 0<ν at v; omega
  have pos : (0:ℝ)<L := by exact_mod_cast (by omega : 0<Nat.clog 2 n)
  have sr : 0<Real.sqrt L := Real.sqrt_pos.mpr pos
  have m : Real.sqrt L≤Real.sqrt M := Real.sqrt_le_sqrt (by exact_mod_cast rel.1)
  have ns : (N:ℝ)≤124*(B+1:ℝ)*n := by exact_mod_cast raw
  have us : (u:ℝ)^2≤(2*(ν:ℝ))^2 := by exact_mod_cast Nat.pow_le_pow_left c 2
  have numerator := mul_le_mul (mul_le_mul_of_nonneg_left ns (by norm_num : (0:ℝ)≤20000)) us (by positivity) (by positivity)
  have ex : 20000*(N:ℝ)*(u:ℝ)^2/Real.sqrt M≤9920000*(n:ℝ)*(B+1:ℝ)*(ν:ℝ)^2/Real.sqrt L := by
    have top : 20000*(N:ℝ)*(u:ℝ)^2≤9920000*(n:ℝ)*(B+1:ℝ)*(ν:ℝ)^2 := by nlinarith only [numerator]
    exact (div_le_div_of_nonneg_right top (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) sr m)
  have Nsq : (N:ℝ)≤(n:ℝ)^2 := by exact_mod_cast hi
  apply mul_le_mul _ (Real.exp_le_exp.mpr ex) (Real.exp_pos _).le (by positivity)
  gcongr

end Paper7.MainSparse

#print axioms Paper7.MainSparse.eventual_size_budget
#print axioms Paper7.MainSparse.initial_physical
#print axioms Paper7.MainSparse.physical_price
