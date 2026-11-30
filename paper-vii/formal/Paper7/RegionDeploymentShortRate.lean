import Paper7.RegionDeploymentBare
/-! D4b on deterministic sequential tapes for logarithmic interfaces. The
sum retains each region's own local height and actual maximum-degree fee.
The public size is measured on the original file. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Source
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

def tariff (x:Source) (C:ℝ) (h:ℕ→ℕ) (v:ℕ):ℝ:=
  (2:ℝ)^(((x.region v).ports:ℝ)+(h v:ℝ)+C*(x.region v).cost)
def totalTariff (x:Source) (C:ℝ) (h:ℕ→ℕ):ℝ:=∑v∈Finset.range x.rows.length,x.tariff C h v

theorem tariff_eq (x:Source) (C:ℝ) (h:ℕ→ℕ) (v:ℕ):x.tariff C h v=
    (x.entries v:ℝ)*((2:ℝ)^(h v))*(2:ℝ)^(C*(x.region v).cost):=by
  unfold tariff entries;rw [Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_natCast,Real.rpow_natCast];norm_cast

theorem bounded_price (x:Source) (C:ℝ) (h T:ℕ→ℕ) (Q:ℕ) (cost:∀v<x.rows.length,T v≤Q*2^(h v)):
    x.priceSum C T≤((Q+1:ℕ):ℝ)*x.totalTariff C h:=by
  unfold priceSum totalTariff;rw [Finset.mul_sum];apply Finset.sum_le_sum;intro v hv
  have work:(T v:ℝ)≤(Q:ℝ)*(2:ℝ)^(h v):=by exact_mod_cast cost v (Finset.mem_range.mp hv)
  have one:1≤(2:ℝ)^(h v):=one_le_pow₀ (by norm_num)
  have both:1+(T v:ℝ)≤((Q:ℝ)+1)*(2:ℝ)^(h v):=by rw [add_mul,one_mul,add_comm ((Q:ℝ)*_)];exact add_le_add one work
  rw [rowPrice,tariff_eq,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right both (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _)).trans_eq;ring

def shortMeasure (b a U:ℕ):ℕ:=
  20*(U+1)+U^(b+1)*slotWidth U+NativeIntegerCRT.width U+U^a+U^a+3

theorem short_polynomial (b a:ℕ):PolyBound (shortMeasure b a):=by
  have n:=PolyBound.identity;have one:=PolyBound.constant 1
  have cap:PolyBound NormalBarrier.Isolation.cap:=(PolyBound.constant 16).mul ((n.add (PolyBound.constant 2)).pow 2)
  have w:PolyBound NativeIntegerCRT.width:=((cap.add one).pow 2).add one
  have s:PolyBound slotWidth:=(w.add one).mul ((((n.add n).add n).add one))
  have initial:=(PolyBound.constant 20).mul (n.add one)
  exact (((((initial.add ((n.pow (b+1)).mul s)).add w).add (n.pow a)).add (n.pow a)).add (PolyBound.constant 3))

theorem short_measure (x:Source) (b a M J:ℕ) (short:∀v<x.rows.length,((x.region v).ports:ℝ)≤b*Real.logb 2 x.limit)
    (m:M≤x.limit^a) (j:J≤x.limit^a):x.measure M J≤shortMeasure b a x.limit:=by
  have count:=Nat.mul_le_mul_right (slotWidth x.limit) (x.small_count b short)
  unfold measure tapeLength shortMeasure;omega

theorem tariff_pos (x:Source) (C:ℝ) (h:ℕ→ℕ):0≤x.totalTariff C h:=by
  apply Finset.sum_nonneg;intro v _;exact Real.rpow_nonneg (by norm_num) _

theorem tariff_one (x:Source) {C:ℝ} (hc:0≤C) (h:ℕ→ℕ) (present:0<x.rows.length):1≤x.totalTariff C h:=by
  have term:1≤x.tariff C h 0:=by
    apply Real.one_le_rpow (by norm_num);apply add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact mul_nonneg hc (CircuitBlocks.fee_nonneg ..)
  exact term.trans (Finset.single_le_sum (f:=x.tariff C h) (fun v _=>Real.rpow_nonneg (by norm_num) _) (Finset.mem_range.mpr present))

theorem short_table (D:Decider) (d:Fin D.k) (b a:ℕ):∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,∃C:ℝ,0≤C ∧
    ∀(x:Source) (f:x.Values) (M J W:ℕ) (h T:ℕ→ℕ),x.Ground f D d M J W T→
    (∀v<x.rows.length,((x.region v).ports:ℝ)≤b*Real.logb 2 x.limit)→M≤x.limit^a→J≤x.limit^a→W≤x.limit^a→
    (∀v<x.rows.length,T v≤x.limit^a*2^(h v))→
    let P:=A*(x.limit+1)^e
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*max 1 (x.totalTariff C h) ∧ FileCall.Returns Z o
      (Fields.word x.original) (Fields.word (bank (x.earlier f x.total))) t P ∧
      ∀q:Key x.limit,q.vertex<x.rows.length→q.ports.length=(x.region q.vertex).ports→
        fetched q (x.earlier f x.total)=x.expected f q:=by
  obtain ⟨Z,o,B,k,c,C,hC,run_⟩:=bare_table D d
  let limit_:=fun U:ℕ=>B*(shortMeasure b a U+1)^k
  have one_:=PolyBound.constant 1;have power:=PolyBound.identity.pow a
  have front:PolyBound limit_:=(PolyBound.constant B).mul (((short_polynomial b a).add one_).pow k)
  have poly:PolyBound (fun U=>2*(limit_ U*(U^a+1))+limit_ U+c*U^a):=
    (((PolyBound.constant 2).mul (front.mul (power.add one_))).add front).add ((PolyBound.constant c).mul power)
  obtain ⟨A,e,pay⟩:=poly;refine ⟨Z,o,A,e,C,hC,?_⟩;intro x f M J W h T ground short ms js ws cost
  let U:=x.limit;let Q:=U^a;let R:=B*(x.measure M J+1)^k;let P:=A*(U+1)^e
  have size:R≤limit_ U:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right (x.short_measure b a M J short ms js) 1) k)
  have bound:2*(limit_ U*(Q+1))+limit_ U+c*Q≤P:=pay U
  have mul_:R*(Q+1)≤limit_ U*(Q+1):=Nat.mul_le_mul_right _ size
  have bill:2*(R*(Q+1))≤P:=by omega
  have sp:c*W≤c*Q:=Nat.mul_le_mul_left c ws
  obtain ⟨t,ht,ret⟩:=run_ x f M J W T ground
  have priced:=x.bounded_price C h T Q cost
  let tail:=x.totalTariff C h;let E:=max 1 tail
  have one:1≤E:=le_max_left ..;have s:tail≤E:=le_max_right ..
  have qb:1≤((Q+1:ℕ):ℝ):=by exact_mod_cast (show 1≤Q+1 by omega)
  have start_:1≤((Q+1:ℕ):ℝ)*E:=one_le_mul_of_one_le_of_one_le qb one
  have sum_:x.priceSum C T≤((Q+1:ℕ):ℝ)*E:=priced.trans (mul_le_mul_of_nonneg_left s (Nat.cast_nonneg _))
  have two:1+x.priceSum C T≤2*(((Q+1:ℕ):ℝ)*E):=by rw [two_mul];exact add_le_add start_ sum_
  have clock:(t:ℝ)≤(P:ℝ)*E:=by
    apply ht.trans;apply (mul_le_mul_of_nonneg_left two (Nat.cast_nonneg R)).trans
    calc (R:ℝ)*(2*(((Q+1:ℕ):ℝ)*E))=((2*(R*(Q+1)):ℕ):ℝ)*E:=by push_cast;ring
         _≤(P:ℝ)*E:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bill) ((zero_le_one' ℝ).trans one)
  exact ⟨t,clock,space_mono ret (show R+c*W≤P by omega),fun q=>x.complete_interface f q⟩

end Paper7.RegionHierarchy.Deployment.Source
#print axioms Paper7.RegionHierarchy.Deployment.Source.short_table
