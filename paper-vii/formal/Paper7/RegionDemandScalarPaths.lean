import Paper7.RegionDemandScalarDynamic
import Paper7.RegionDemandFixedPath
/-! Path charging of the actual same-machine stack recurrence. An expensive
private computation is charged at the endpoint of one actual path prefix. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Scalar
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def multiple (P Q:ℕ):=3*P*(Q+1)+1

theorem path_bound (x:Source) (T h:ℕ→ℕ) (Q P:ℕ) (small:∀v<x.rows.length,T v≤Q*2^h v)
    (n v:ℕ) (rank:v<n) (live:v<x.rows.length):∃e xs,Demand.Path x v e xs ∧
    charge x P T n v≤multiple P Q^xs.length*2^h e:=by
  induction n generalizing v with
  | zero=>omega
  | succ n ih=>
    let B:=multiple P Q
    let best:=RegionHierarchy.largest (charge x P T n) (predecessors x v)
    let own:=2^h v
    have pos:0<own:=Nat.two_pow_pos _
    have t:T v≤Q*own:=small v live
    change ∃e xs,Demand.Path x v e xs ∧ P*(1+T v+best)≤B^xs.length*2^h e
    by_cases here:best≤Q*own
    · refine ⟨v,[v],.stop _,?_⟩
      have plus:1+T v+best≤(3*(Q+1))*own:=by rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul];omega
      have whole:P*(1+T v+best)≤(3*P*(Q+1))*own:=(Nat.mul_le_mul_left P plus).trans_eq (by ring)
      have cap:3*P*(Q+1)≤B:=Nat.le_succ _
      change _≤B^1*own;rw [pow_one];exact whole.trans (Nat.mul_le_mul_right _ cap)
    · have more:Q*own<best:=lt_of_not_ge here
      obtain ⟨w,mem,eq⟩:=RegionHierarchy.largest_attained (charge x P T n) (predecessors x v) ((Nat.zero_le _).trans_lt more)
      obtain ⟨edge,drop⟩:=List.mem_filter.mp mem;have less:w<v:=of_decide_eq_true drop
      obtain ⟨e,xs,path,fee⟩:=ih w (by omega) (less.trans live)
      have dom:1+T v+best≤3*best:=by omega
      have le_:3*P≤B:=(show 3*P≤3*P*(Q+1) from Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_succ _)
      have step:P*(1+T v+best)≤B*best:=(Nat.mul_le_mul_left P dom).trans (by rw [←Nat.mul_assoc,Nat.mul_comm P 3];exact Nat.mul_le_mul_right _ le_)
      change charge x P T n w=best at eq
      have achieve:best≤B^xs.length*2^h e:=eq ▸ fee
      refine ⟨e,v::xs,.next edge less path,step.trans ((Nat.mul_le_mul_left _ achieve).trans_eq ?_)⟩
      rw [List.length_cons,pow_succ',Nat.mul_assoc]

theorem occupies (D:Demand.Path x v e xs):0<xs.length:=by cases D <;>exact Nat.zero_lt_succ _

theorem poly_power {f:ℕ→ℕ} (h:PolyBound f):∃k:ℕ,∀U,2≤U→f U≤U^k:=by
  obtain ⟨A,e,bound⟩:=h;refine ⟨A+2*e,?_⟩;intro U large
  have coef:A≤U^A:=Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left large A)
  have base:U+1≤U^2:=by rw [pow_two];nlinarith
  rw [pow_add,pow_mul];exact (bound U).trans (Nat.mul_le_mul coef (Nat.pow_le_pow_left base e))

theorem d4a (D:Decider) (d:Fin D.k) (a:ℕ):∃Z:Routine,∃A e k:ℕ,
    ∀(q:Demand.Query) (f:q.x.Values) (M J W:ℕ) (T h:ℕ→ℕ),q.x.Ground f D d M J W T→
    Demand.Limits q.x a M J W T h→(∀v<q.x.rows.length,Shape (q.x.region v))→
    ∃t:ℕ,∃i xs,Demand.Path q.x q.v i xs ∧ xs.length≤q.x.rows.length ∧
    (t:ℝ)≤(2:ℝ)^((h i:ℝ)+(k:ℝ)*xs.length*Real.logb 2 q.x.limit) ∧
    Z.takes q.file (f q.v (Source.number q.pins)).file t (A*(q.x.limit+1)^e):=by
  obtain ⟨Z,B,b,G,g,execute⟩:=dynamic D d
  let cap:=fun U:ℕ=>U+U^a+U^a+U^a
  let fee:=fun U:ℕ=>B*(cap U+1)^b
  let shell:=fun U:ℕ=>G*(cap U+1)^g
  let lap:=fun U:ℕ=>multiple (fee U) (U^a)
  let outer:=fun U:ℕ=>2*(shell U)+1
  have id_:=PolyBound.identity;have one:=PolyBound.constant 1;have power:=id_.pow a
  have cp:PolyBound cap:=((id_.add power).add power).add power
  have bb:PolyBound fee:=(PolyBound.constant B).mul ((cp.add one).pow b)
  have sh:PolyBound shell:=(PolyBound.constant G).mul ((cp.add one).pow g)
  have lp:PolyBound lap:=(((PolyBound.constant 3).mul bb).mul (power.add one)).add one
  have ou:PolyBound outer:=((PolyBound.constant 2).mul sh).add one
  obtain ⟨k,unit⟩:=poly_power (ou.mul lp)
  obtain ⟨A,e,space_⟩:=sh
  refine ⟨Z,A,e,k,?_⟩;intro q f M J W T h gr limits form
  let U:=q.x.limit;let n:=U+M+J+W;let P:=B*(n+1)^b;let H:=G*(n+1)^g
  have size:n≤cap U:=by dsimp only [n,cap,U];have:=limits.words;have:=limits.queries;have:=limits.space;omega
  have p:P≤fee U:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) b)
  have o:H≤shell U:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) g)
  obtain ⟨t,ht,ret⟩:=execute q f M J W T gr form
  obtain ⟨i,xs,path,fee_⟩:=path_bound q.x T h (U^a) P limits.time (q.v+1) q.v (Nat.lt_succ_self _) q.live
  let fee₀:=charge q.x P T (q.v+1) q.v;let w:=lap U^xs.length*2^h i
  have m:multiple P (U^a)≤lap U:=Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 p)) _
  have f0:fee₀≤w:=fee_.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left m _))
  have lpos:0<lap U:=Nat.zero_lt_succ _;have wp:0<w:=Nat.mul_pos (pow_pos lpos _) (Nat.two_pow_pos _)
  change t≤H*(fee₀+1) at ht
  have clock:t≤H*(2*w):=ht.trans (Nat.mul_le_mul_left H (by omega))
  have len:=occupies path
  have head:2*H≤outer U:=(Nat.mul_le_mul_left 2 o).trans (Nat.le_succ _)
  have op:1≤outer U:=by dsimp only [outer];omega
  have factor:2*H≤outer U^xs.length:=head.trans ((pow_one (outer U)).symm.le.trans (Nat.pow_le_pow_right (by omega) len))
  have U2:2≤U:=by dsimp only [U,Source.limit];omega
  have const_:outer U*lap U≤U^k:=unit U U2
  have cg:(outer U*lap U)^xs.length≤(U^k)^xs.length:=Nat.pow_le_pow_left const_ _
  have final:t≤(U^k)^xs.length*2^h i:=by
    calc t≤(2*H)*w:=clock.trans_eq (by ring)
         _≤outer U^xs.length*w:=Nat.mul_le_mul_right _ factor
         _=(outer U*lap U)^xs.length*2^h i:=by rw [Nat.mul_pow];dsimp only [w];ring
         _≤_:=Nat.mul_le_mul_right _ cg
  have pos:0<(U:ℝ):=by exact_mod_cast (show 0<U by omega)
  have log_:(2:ℝ)^((k:ℝ)*xs.length*Real.logb 2 U)=((U^k)^xs.length:ℕ):=by
    rw [mul_comm ((k:ℝ)*xs.length),Real.rpow_mul (by norm_num:0≤(2:ℝ)),Real.rpow_logb (by norm_num) (by norm_num) pos,
      ←Nat.cast_mul,Real.rpow_natCast,pow_mul,Nat.cast_pow,Nat.cast_pow]
  refine ⟨t,i,xs,path,path.length_rank.trans q.live,?_,space_mono ret (o.trans (space_ U))⟩
  rw [Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_natCast,log_,mul_comm];exact_mod_cast final

end Paper7.RegionHierarchy.Deployment.Demand.Scalar
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Scalar.d4a
