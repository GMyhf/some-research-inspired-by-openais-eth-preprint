import Paper7.RegionDemandDynamicPath
import Paper7.RegionHierarchyRate
/-! D4a, uniformly in the input dependency depth and in all inner
incidence graphs, from the original bare bit file to a canonical signed
root result on a fixed ordinary multitape machine. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Dynamic
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem d4a (D:Decider) (d:Fin D.k) (a:ℕ):∃Z:Routine,∃A e C k:ℕ,
    ∀(q:Demand.Query) (f:q.x.Values) (M J W:ℕ) (T h:ℕ→ℕ),q.x.Ground f D d M J W T→
    Demand.Limits q.x a M J W T h→
    ∃t:ℕ,∃i xs,Demand.Path q.x q.v i xs ∧ xs.length≤q.x.rows.length ∧
    (t:ℝ)≤(2:ℝ)^((h i:ℝ)+(C:ℝ)*(xs.map (fun v=>(q.x.region v).cost)).sum+(k:ℝ)*xs.length*Real.logb 2 q.x.limit) ∧
    Z.takes q.file (f q.v (Source.number q.pins)).file t (A*(q.x.limit+1)^e):=by
  obtain ⟨Z,B,b,G,g,K,execute⟩:=ordinary D d
  let cap:=fun U:ℕ=>U+U^a+U^a+U^a
  let fee:=fun U:ℕ=>B*(cap U+1)^b
  let shell:=fun U:ℕ=>G*(cap U+1)^g
  let lap:=fun U:ℕ=>Scalar.multiple (fee U) (U^a)
  let outer:=fun U:ℕ=>2*(shell U)+1
  have id_:=PolyBound.identity;have one:=PolyBound.constant 1;have power:=id_.pow a
  have cp:PolyBound cap:=((id_.add power).add power).add power
  have bb:PolyBound fee:=(PolyBound.constant B).mul ((cp.add one).pow b)
  have sh:PolyBound shell:=(PolyBound.constant G).mul ((cp.add one).pow g)
  have lp:PolyBound lap:=(((PolyBound.constant 3).mul bb).mul (power.add one)).add one
  have ou:PolyBound outer:=((PolyBound.constant 2).mul sh).add one
  obtain ⟨k,unit⟩:=Scalar.poly_power (ou.mul lp)
  obtain ⟨A,e,space_⟩:=sh
  refine ⟨Z,A,e,K,k+1,?_⟩;intro q f M J W T h gr limits
  let U:=q.x.limit;let n:=U+M+J+W;let P:=B*(n+1)^b;let H:=G*(n+1)^g
  have size:n≤cap U:=by dsimp only [n,cap,U];have:=limits.words;have:=limits.queries;have:=limits.space;omega
  have p:P≤fee U:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) b)
  have o:H≤shell U:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) g)
  obtain ⟨t,ht,ret⟩:=execute q f M J W T gr
  obtain ⟨i,xs,path,fee_⟩:=path_bound q.x T h (U^a) P K limits.time (q.v+1) q.v (Nat.lt_succ_self _) q.live
  let fee₀:=charge q.x P K T (q.v+1) q.v;let w:=lap U^xs.length*2^(h i+accumulated q.x K xs)
  have m:Scalar.multiple P (U^a)≤lap U:=Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 p)) _
  have f0:fee₀≤w:=fee_.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left m _))
  have lpos:0<lap U:=Nat.zero_lt_succ _;have wp:0<w:=Nat.mul_pos (pow_pos lpos _) (Nat.two_pow_pos _)
  change t≤H*(fee₀+1) at ht
  have clock:t≤H*(2*w):=ht.trans (Nat.mul_le_mul_left H (by omega))
  have len:=Scalar.occupies path
  have head:2*H≤outer U:=(Nat.mul_le_mul_left 2 o).trans (Nat.le_succ _)
  have op:1≤outer U:=by dsimp only [outer];omega
  have factor:2*H≤outer U^xs.length:=head.trans ((pow_one (outer U)).symm.le.trans (Nat.pow_le_pow_right (by omega) len))
  have U2:2≤U:=by dsimp only [U,Source.limit];omega
  have const_:outer U*lap U≤U^k:=unit U U2
  have cg:(outer U*lap U)^xs.length≤(U^k)^xs.length:=Nat.pow_le_pow_left const_ _
  have final:t≤(U^k)^xs.length*2^(h i+accumulated q.x K xs):=by
    calc t≤(2*H)*w:=clock.trans_eq (by ring)
         _≤outer U^xs.length*w:=Nat.mul_le_mul_right _ factor
         _=(outer U*lap U)^xs.length*2^(h i+accumulated q.x K xs):=by rw [Nat.mul_pow];dsimp only [w];ring
         _≤_:=Nat.mul_le_mul_right _ cg
  have pos:0<(U:ℝ):=by exact_mod_cast (show 0<U by omega)
  have log_:(2:ℝ)^((k:ℝ)*xs.length*Real.logb 2 U)=((U^k)^xs.length:ℕ):=by
    rw [mul_comm ((k:ℝ)*xs.length),Real.rpow_mul (by norm_num:0≤(2:ℝ)),Real.rpow_logb (by norm_num) (by norm_num) pos,
      ←Nat.cast_mul,Real.rpow_natCast,pow_mul,Nat.cast_pow,Nat.cast_pow]
  let sum_:ℝ:=(xs.map (fun v=>(q.x.region v).cost)).sum
  let lg:=Real.logb 2 U
  have ceil_:(accumulated q.x K xs:ℝ)≤(K:ℝ)*sum_+xs.length:=rounded q.x K xs
  have logpos:1≤lg:=RegionHierarchy.log_large U U2
  have absorbed:(xs.length:ℝ)≤xs.length*lg:=le_mul_of_one_le_right (Nat.cast_nonneg _) logpos
  have exponent:((h i+accumulated q.x K xs:ℕ):ℝ)+(k:ℝ)*xs.length*lg≤
      (h i:ℝ)+(K:ℝ)*sum_+(k+1:ℕ)*xs.length*lg:=by
    push_cast;rw [add_mul,one_mul,add_mul];linarith only [ceil_,absorbed]
  have convert:((U^k)^xs.length*2^(h i+accumulated q.x K xs):ℕ)=
      2^(h i+accumulated q.x K xs)*(U^k)^xs.length:=Nat.mul_comm ..
  rw [convert] at final
  have bound:(t:ℝ)≤(2:ℝ)^(((h i+accumulated q.x K xs:ℕ):ℝ)+(k:ℝ)*xs.length*lg):=by
    rw [Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_natCast,show (2:ℝ)^((k:ℝ)*xs.length*lg)=_ from log_]
    exact_mod_cast final
  exact ⟨t,i,xs,path,path.length_rank.trans q.live,bound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) exponent),
    space_mono ret (o.trans (space_ U))⟩

end Paper7.RegionHierarchy.Deployment.Demand.Dynamic
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Dynamic.d4a
