import Paper7.RegionRamExecution
import Paper7.RegionDeploymentShortRate
/-! Run the emitted counter from the original file to its own stop mark.
Each dependency is read from its completed row. The time is summed by
the number of external assignments of each actual region. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Ram
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

def schedule (g:ℕ→ℕ):ℕ→ℕ→ℕ
  | _,0=>0
  | s,n+1=>g s+schedule g (s+1) n

theorem sum_schedule (g:ℕ→ℕ) (s n:ℕ):schedule g s n=∑i∈Finset.range n,g (s+i):=by
  induction n generalizing s with
  | zero=>simp [schedule]
  | succ n ih=>
    rw [schedule,Finset.sum_range_succ',ih,Nat.add_zero,Nat.add_comm (g s)];congr 1
    apply Finset.sum_congr rfl;intro i _;congr 1;omega

theorem loop {z:Program} (x:Source) (f:x.Values) (W:ℕ) (work:ℕ→ℕ)
    (step_:∀t<x.total,∀m:Tables.Memory,Ready x f m t→∃u≤W*work t,∃m',Ready x f m' (t+1) ∧
      Visit z (cells x) W (tagged x t) (tagged x (t+1)) m m' u) (b s:ℕ) (left:s+b=x.total)
    (m:Tables.Memory) (prior:Ready x f m s):
    ∃u≤W*schedule work s b,∃out,Ready x f out x.total ∧ Loop z (cells x) W (tagged x s) m out u:=by
  induction b generalizing s m with
  | zero=>
    have end_:s=x.total:=by omega
    refine ⟨0,Nat.zero_le _,m,end_ ▸ prior,.stopped _ _ ?_⟩
    rw [tagged,decide_eq_true end_.ge];rfl
  | succ b ih=>
    have live:s<x.total:=by omega
    obtain ⟨t,ht,m',valid,act⟩:=step_ s live m prior
    obtain ⟨u,hu,out,complete,tail⟩:=ih (s+1) (by omega) m' valid
    exact ⟨t+u,by rw [schedule,Nat.mul_add];exact Nat.add_le_add ht hu,out,complete,.step act tail⟩

def unit (x:Source) (K:ℕ) (T:ℕ→ℕ) (v:ℕ):ℕ:=2^Demand.Dynamic.toll K (x.region v)*(1+T v)

theorem rounded_unit (x:Source) (K:ℕ) (T:ℕ→ℕ) (v:ℕ):((unit x K T v:ℕ):ℝ)≤2*x.rowPrice K T v:=by
  have up:(Demand.Dynamic.toll K (x.region v):ℝ)≤(K:ℝ)*(x.region v).cost+1:=
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (CircuitBlocks.fee_nonneg ..))).le
  have pow_:((2^Demand.Dynamic.toll K (x.region v):ℕ):ℝ)≤(2:ℝ)^((K:ℝ)*(x.region v).cost)*2:=by
    rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) up).trans_eq
    rw [Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_one]
  rw [unit,Nat.cast_mul,Nat.cast_add,Nat.cast_one];apply (mul_le_mul_of_nonneg_right pow_ (by positivity:0≤(1:ℝ)+T v)).trans_eq
  unfold Source.rowPrice;ring

theorem clocked (x:Source) (K:ℕ) (T:ℕ→ℕ):
    (schedule (fun t=>unit x K T (x.vertex t)) 0 x.total:ℝ)≤2*x.priceSum K T:=by
  rw [sum_schedule,Nat.cast_sum];simp only [Nat.zero_add]
  calc (∑t∈Finset.range x.total,(unit x K T (x.vertex t):ℝ))≤∑t∈Finset.range x.total,2*x.rowPrice K T (x.vertex t):=
        Finset.sum_le_sum (fun t _=>rounded_unit x K T _)
       _=2*x.priceSum K T:=by rw [←Finset.mul_sum];exact congrArg (fun z:ℝ=>2*z) (x.sum_rows (x.rowPrice K T) x.rows.length)

theorem solved {D:Decider} {d:Fin D.k} (z:Control D d):∃A e K:ℕ,∀(x:Source) (f:x.Values)
    (M J W:ℕ) (T:ℕ→ℕ),x.Ground f D d M J W T→let P:=A*(x.limit+M+J+W+1)^e
    ∃t:ℕ,∃m:Tables.Memory,(t:ℝ)≤(P:ℝ)*(1+x.priceSum K T) ∧
    Runs z.program x.original (cells x) P m t ∧ Ready x f m x.total:=by
  obtain ⟨B,b,K,step_⟩:=one z
  let local_:=fun n:ℕ=>B*(n+1)^b
  have lo:PolyBound local_:=(PolyBound.constant B).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow b)
  obtain ⟨A,e,pay⟩:=((PolyBound.constant 2).mul lo).add (setup_poly z)
  refine ⟨A,e,K,?_⟩;intro x f M J W T ground
  let N:=x.limit+M+J+W;let P:=A*(N+1)^e;let V:=local_ N;let H:=setup z N
  have cap:2*V+H≤P:=pay N
  have len:x.original.length≤limit N:=by dsimp only [limit,N,Source.limit];omega
  have reserve:z.boot.fee N≤H:=by dsimp only [H,setup];omega
  obtain ⟨k,hk,start⟩:=z.boot.bound x N H len reserve;rw [boot_eq x f] at start
  let g:=fun t=>unit x K T (x.vertex t)
  have blank:Ready x f (fun _=>false) 0:=by intro j impossible;omega
  obtain ⟨u,hu,out,ready,tail⟩:=loop x f V g (step_ x f M J W T ground) x.total 0 (Nat.zero_add _) _ blank
  have priced:((schedule g 0 x.total:ℕ):ℝ)≤2*x.priceSum K T:=clocked x K T
  have middle:(u:ℝ)≤((2*V:ℕ):ℝ)*x.priceSum K T:=by
    apply (Nat.cast_le.mpr hu).trans;rw [Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left priced (Nat.cast_nonneg V)).trans_eq;push_cast;ring
  refine ⟨k+u,out,?_,⟨_,k,u,space_mono start (show H≤P by omega),tail.space (show V≤P by omega),rfl⟩,ready⟩
  rw [Nat.cast_add,mul_add,mul_one]
  exact add_le_add (Nat.cast_le.mpr (show k≤P by omega)) (middle.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show 2*V≤P by omega)) (x.priceSum_pos (Nat.cast_nonneg K) T)))

end Paper7.RegionHierarchy.Deployment.Ram
#print axioms Paper7.RegionHierarchy.Deployment.Ram.solved
