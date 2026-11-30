import Paper7.RegionDemandRegional
import Paper7.RegionDemandPaths
/-! For every fixed maximum dependency depth the actual regional constructor
can be composed finitely. No tables are built at any level. The selected
machine and polynomial in this theorem may depend on that maximum depth. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Limits (x:Source) (a M J W:ℕ) (T h:ℕ→ℕ):Prop where
  words:M≤x.limit^a
  queries:J≤x.limit^a
  space:W≤x.limit^a
  time:∀v<x.rows.length,T v≤x.limit^a*2^(h v)

def AtLevel (D:Decider) (d:Fin D.k) (Z:Decider) (o:Fin Z.k) (a n A e:ℕ) (C:ℝ):Prop:=
  ∀(q:Query) (f:q.x.Values) (M J W:ℕ) (T h:ℕ→ℕ),q.x.Ground f D d M J W T→
  Limits q.x a M J W T h→Within q.x n q.v→let P:=A*(q.x.limit+1)^e
  ∃t:ℕ,(t:ℝ)≤(P:ℝ)*price q.x h C n q.v ∧ FileCall.Returns Z o (Fields.word q.file)
    (Fields.word (f q.v (Source.number q.pins)).file) t P

def overhead (B b a U:ℕ):=B*(U+U^a+U^a+1)^b

theorem overhead_poly (B b a:ℕ):PolyBound (overhead B b a):=by
  have n:=PolyBound.identity;have z:=n.pow a
  exact (PolyBound.constant B).mul ((((n.add z).add z).add (PolyBound.constant 1)).pow b)

theorem overhead_fit (B b:ℕ) {x:Source} {a M J W:ℕ} {T h:ℕ→ℕ} (limit:Limits x a M J W T h):
    B*(x.limit+M+J+1)^b≤overhead B b a x.limit:=
  Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by have:=limit.words;have:=limit.queries;omega) b)

theorem base (D:Decider) (d:Fin D.k) (a:ℕ):∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,∃C:ℝ,0≤C ∧ AtLevel D d Z o a 0 A e C:=by
  obtain ⟨Z,o,B,b,c,C,hC,run_⟩:=leaf D d
  let fee:=overhead B b a
  have core:=overhead_poly B b a;have exp:=PolyBound.identity.pow a
  have poly:PolyBound (fun U=>fee U*(U^a+1)+fee U+c*U^a):=
    ((core.mul (exp.add (PolyBound.constant 1))).add core).add ((PolyBound.constant c).mul exp)
  obtain ⟨A,e,pay⟩:=poly;refine ⟨Z,o,A,e,C,hC,?_⟩;intro q f M J W T h ground limits level
  let U:=q.x.limit;let Q:=U^a;let R:=B*(U+M+J+1)^b;let P:=A*(U+1)^e
  let z:ℝ:=(2:ℝ)^(h q.v);let g:=multiplier q.x C q.v
  have z1:1≤z:=one_le_pow₀ (by norm_num);have z0:0≤z:=(zero_le_one' ℝ).trans z1
  have g0:0≤g:=Real.rpow_nonneg (by norm_num) _
  have small:R≤fee U:=overhead_fit B b limits;have bill:fee U*(Q+1)+fee U+c*Q≤P:=pay U
  have room:c*W≤c*Q:=Nat.mul_le_mul_left c limits.space
  have cap:R*(Q+1)≤P:=(Nat.mul_le_mul_right (Q+1) small).trans (by omega)
  have tt:(T q.v:ℝ)≤(Q:ℝ)*z:=by
    change (T q.v:ℝ)≤((q.x.limit^a:ℕ):ℝ)*(2:ℝ)^(h q.v)
    exact_mod_cast limits.time q.v q.live
  have tbound:1+(T q.v:ℝ)≤((Q+1:ℕ):ℝ)*z:=by push_cast;rw [add_mul,one_mul,add_comm ((Q:ℝ)*z)];exact add_le_add z1 tt
  obtain ⟨t,ht,ret⟩:=run_ q f M J W T ground level
  refine ⟨t,?_,space_mono ret (show R+c*W≤P by omega)⟩
  change (t:ℝ)≤(R:ℝ)*((1+(T q.v:ℝ))*g) at ht
  change (t:ℝ)≤(P:ℝ)*(z*g)
  apply ht.trans;calc (R:ℝ)*((1+(T q.v:ℝ))*g)≤(R:ℝ)*((((Q+1:ℕ):ℝ)*z)*g):=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tbound g0) (Nat.cast_nonneg _)
                   _=((R*(Q+1):ℕ):ℝ)*(z*g):=by push_cast;ring
                   _≤(P:ℝ)*(z*g):=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (mul_nonneg z0 g0)

theorem higher {D:Decider} {d:Fin D.k} {V:Decider} {v:Fin V.k} {a n B b:ℕ} {C:ℝ}
    (hC:0≤C) (prior:AtLevel D d V v a n B b C):∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,∃K:ℝ,0≤K ∧ AtLevel D d Z o a (n+1) A e K:=by
  obtain ⟨Z,o,G,g,c,K,hK,run_⟩:=regional D d V v
  let C':=max C K;let fee:=overhead G g a;let childFee:=fun U:ℕ=>B*(U+1)^b
  have core:=overhead_poly G g a;have exp:=PolyBound.identity.pow a
  have down:PolyBound childFee:=⟨B,b,fun _=>le_rfl⟩
  have poly:PolyBound (fun U=>fee U*(U^a+childFee U+2)+fee U+c*(U^a+childFee U)):=
    ((core.mul ((exp.add down).add (PolyBound.constant 2))).add core).add ((PolyBound.constant c).mul (exp.add down))
  obtain ⟨A,e,pay⟩:=poly;refine ⟨Z,o,A,e,C',hC.trans (le_max_left ..),?_⟩;intro q f M J W T h ground limits level
  let U:=q.x.limit;let Q:=U^a;let R:=G*(U+M+J+1)^g;let B₀:=childFee U;let P:=A*(U+1)^e
  let best:=largest (price q.x h C' n) (predecessors q.x q.v)
  let F:=⌈(B₀:ℝ)*best⌉₊;let here:ℝ:=(2:ℝ)^(h q.v);let top:=max here best
  have best0:0≤best:=by
    have non (xs:List ℕ):0≤largest (price q.x h C' n) xs:=by
      induction xs with
      | nil=>rfl
      | cons w xs ih=>exact ih.trans (le_max_right ..)
    exact non _
  have covers:Gives V v q f F B₀:=by
    intro k edge;let req:=q.child k edge
    obtain ⟨t,ht,ret⟩:=prior req f M J W T h ground limits (level k edge)
    have fits:k.vertex∈predecessors q.x q.v:=List.mem_filter.mpr ⟨edge.1,decide_eq_true edge.2.1⟩
    have rate:price q.x h C n k.vertex≤best:=
      (price_mono q.x h (le_max_left C K) n k.vertex).trans (price_mem _ _ fits)
    have le:(t:ℝ)≤(F:ℝ):=ht.trans ((mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg B₀)).trans (Nat.le_ceil _))
    exact ⟨t,by exact_mod_cast le,ret⟩
  obtain ⟨t,ht,ret⟩:=run_ q f M J W T F B₀ ground covers
  have cost:R≤fee U:=overhead_fit G g limits
  have bill:fee U*(Q+B₀+2)+fee U+c*(Q+B₀)≤P:=pay U
  have small:W≤Q:=limits.space
  have use:c*max W B₀≤c*(Q+B₀):=Nat.mul_le_mul_left c (by omega)
  have cap:R*(Q+B₀+2)≤P:=(Nat.mul_le_mul_right (Q+B₀+2) cost).trans (by omega)
  have htop:here≤top:=le_max_left ..;have btop:best≤top:=le_max_right ..
  have one:1≤top:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans htop
  have tt:(T q.v:ℝ)≤(Q:ℝ)*top:=by
    have at_:(T q.v:ℝ)≤(Q:ℝ)*here:=by
      change (T q.v:ℝ)≤((q.x.limit^a:ℕ):ℝ)*(2:ℝ)^(h q.v)
      exact_mod_cast limits.time q.v q.live
    exact at_.trans (mul_le_mul_of_nonneg_left htop (Nat.cast_nonneg _))
  have ff:(F:ℝ)≤(B₀:ℝ)*top+1:=
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg B₀) best0)).le.trans (add_le_add_right (mul_le_mul_of_nonneg_left btop (Nat.cast_nonneg _)) _)
  have total:((1+T q.v+F:ℕ):ℝ)≤((Q+B₀+2:ℕ):ℝ)*top:=by
    push_cast;rw [add_mul,add_mul,two_mul];linarith only [tt,ff,one]
  have up:multiplier q.x K q.v≤multiplier q.x C' q.v:=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (le_max_right ..) (CircuitBlocks.fee_nonneg ..))
  have h0:0≤multiplier q.x K q.v:=Real.rpow_nonneg (by norm_num) _
  have g0:0≤multiplier q.x C' q.v:=Real.rpow_nonneg (by norm_num) _
  have top0:0≤top:=(zero_le_one' ℝ).trans one
  refine ⟨t,?_,space_mono ret (show R+c*max W B₀≤P by omega)⟩
  change (t:ℝ)≤(P:ℝ)*(top*multiplier q.x C' q.v)
  apply ht.trans
  calc (R:ℝ)*((1+T q.v+F:ℕ):ℝ)*multiplier q.x K q.v≤(R:ℝ)*(((Q+B₀+2:ℕ):ℝ)*top)*multiplier q.x C' q.v:=
          mul_le_mul (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _)) up h0 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) top0))
       _=((R*(Q+B₀+2):ℕ):ℝ)*(top*multiplier q.x C' q.v):=by push_cast;ring
       _≤(P:ℝ)*(top*multiplier q.x C' q.v):=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (mul_nonneg top0 g0)

theorem fixed_depth (D:Decider) (d:Fin D.k) (a n:ℕ):∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,∃C:ℝ,0≤C ∧ AtLevel D d Z o a n A e C:=by
  induction n with
  | zero=>exact base D d a
  | succ n ih=>obtain ⟨_,_,_,_,_,hc,h⟩:=ih;exact higher hc h

end Paper7.RegionHierarchy.Deployment.Demand
#print axioms Paper7.RegionHierarchy.Deployment.Demand.fixed_depth
