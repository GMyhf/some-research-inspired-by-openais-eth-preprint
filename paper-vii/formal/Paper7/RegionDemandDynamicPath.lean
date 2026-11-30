import Paper7.RegionDemandDynamicMachine
import Paper7.RegionDemandScalarPaths
/-! The maximum in the shared-stack time bound is attained at one
genuine path prefix. The local height of its last region and the fee
of every region on that prefix are charged exactly once. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Dynamic
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def accumulated (x:Source) (K:ℕ) (xs:List ℕ):ℕ:=(xs.map (fun v=>toll K (x.region v))).sum

theorem path_bound (x:Source) (T h:ℕ→ℕ) (Q P K:ℕ) (small:∀v<x.rows.length,T v≤Q*2^h v)
    (n v:ℕ) (rank:v<n) (live:v<x.rows.length):∃e xs,Demand.Path x v e xs ∧
    charge x P K T n v≤Scalar.multiple P Q^xs.length*2^(h e+accumulated x K xs):=by
  induction n generalizing v with
  | zero=>omega
  | succ n ih=>
    let B:=Scalar.multiple P Q
    let best:=RegionHierarchy.largest (charge x P K T n) (predecessors x v)
    let own:=2^h v;let A:=toll K (x.region v)
    have pos:0<own:=Nat.two_pow_pos _;have t:T v≤Q*own:=small v live
    change ∃e xs,Demand.Path x v e xs ∧ 2^A*(P*(1+T v+best))≤B^xs.length*2^(h e+accumulated x K xs)
    by_cases stop:best≤Q*own
    · refine ⟨v,[v],.stop _,?_⟩
      have short:1+T v+best≤(3*(Q+1))*own:=by rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul];omega
      have local_:P*(1+T v+best)≤B*own:=by
        calc _≤P*((3*(Q+1))*own):=Nat.mul_le_mul_left P short
             _=(3*P*(Q+1))*own:=by ring
             _≤B*own:=Nat.mul_le_mul_right _ (Nat.le_succ _)
      change 2^A*(P*(1+T v+best))≤B^1*2^(h v+(A+0))
      rw [Nat.add_zero,pow_one,pow_add]
      exact (Nat.mul_le_mul_left (2^A) local_).trans_eq (by dsimp only [own];ring)
    · have more:Q*own<best:=lt_of_not_ge stop
      obtain ⟨w,mem,eq⟩:=RegionHierarchy.largest_attained (charge x P K T n) (predecessors x v) ((Nat.zero_le _).trans_lt more)
      obtain ⟨edge,drop⟩:=List.mem_filter.mp mem;have less:w<v:=of_decide_eq_true drop
      obtain ⟨e,xs,path,limit⟩:=ih w (by omega) (less.trans live)
      have dom:1+T v+best≤3*best:=by omega
      have le_:3*P≤B:=(show 3*P≤3*P*(Q+1) from Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_succ _)
      have step:P*(1+T v+best)≤B*best:=(Nat.mul_le_mul_left P dom).trans (by rw [←Nat.mul_assoc,Nat.mul_comm P 3];exact Nat.mul_le_mul_right _ le_)
      change charge x P K T n w=best at eq
      have cap:best≤B^xs.length*2^(h e+accumulated x K xs):=eq ▸ limit
      refine ⟨e,v::xs,.next edge less path,(Nat.mul_le_mul_left (2^A) (step.trans (Nat.mul_le_mul_left B cap))).trans_eq ?_⟩
      change 2^A*(B*(B^xs.length*2^(h e+accumulated x K xs)))=B^(xs.length+1)*2^(h e+(A+accumulated x K xs))
      rw [show h e+(A+accumulated x K xs)=A+(h e+accumulated x K xs) by omega,pow_add 2 A,pow_succ B];ring

theorem rounded (x:Source) (K:ℕ) (xs:List ℕ):
    (accumulated x K xs:ℝ)≤(K:ℝ)*(xs.map (fun v=>(x.region v).cost)).sum+xs.length:=by
  induction xs with
  | nil=>simp [accumulated]
  | cons v xs ih=>
    have fee:(toll K (x.region v):ℝ)≤(K:ℝ)*(x.region v).cost+1:=
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (CircuitBlocks.fee_nonneg ..))).le
    change ((toll K (x.region v)+accumulated x K xs:ℕ):ℝ)≤_
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add]
    linarith only [fee,ih]

end Paper7.RegionHierarchy.Deployment.Demand.Dynamic
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Dynamic.path_bound
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Dynamic.rounded
