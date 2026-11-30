import Paper7.RegionRamTraversal
import Paper7.RegionRamComplete
/-! D4b for arbitrary external widths on the bit-addressed RAM. A single
fixed program takes the original ordered region descriptors, starts with
blank RAM, and returns every signed D2 table bit. Each row is evaluated by the original
adaptive ground program and the physical signed D2 implementation. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Ram
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

theorem d4b (D:Decider) (d:Fin D.k) (a:ℕ):∃z:Program,∃A e K:ℕ,
    ∀(x:Source) (f:x.Values) (M J W:ℕ) (T h:ℕ→ℕ),x.Ground f D d M J W T→Demand.Limits x a M J W T h→
    let P:=A*(x.limit+1)^e
    ∃t:ℕ,∃m:Tables.Memory,
      (t:ℝ)≤(P:ℝ)*max 1 (x.totalTariff K h) ∧
      Runs z x.original (cells x) P m t ∧ Complete x f m ∧
      cells x≤P*max 1 (∑v∈Finset.range x.rows.length,2^(x.region v).ports) ∧
      ∀k:Word,cells x<2^k.length→m k=false:=by
  obtain ⟨z⟩:=controller D d
  obtain ⟨B,b,K,run_⟩:=solved z
  let n:=fun U:ℕ=>U+U^a+U^a+U^a
  let base:=fun U:ℕ=>B*(n U+1)^b
  let public_:=fun U:ℕ=>8*(bound U+1)^2
  have one:=PolyBound.constant 1;have id_:=PolyBound.identity;have power:=id_.pow a
  have count:PolyBound n:=((id_.add power).add power).add power
  have bl:PolyBound base:=(PolyBound.constant B).mul ((count.add one).pow b)
  have addr:PolyBound public_:=(PolyBound.constant 8).mul ((bound_polynomial.add one).pow 2)
  obtain ⟨A,e,pay⟩:=((((PolyBound.constant 2).mul bl).mul (power.add one)).add bl).add addr
  refine ⟨z.program,A,e,K,?_⟩;intro x f M J W T h gr limits
  let U:=x.limit;let N:=U+M+J+W;let Q:=U^a;let H:=B*(N+1)^b;let P:=A*(U+1)^e
  have within:N≤n U:=by dsimp only [N,n,U];have:=limits.words;have:=limits.queries;have:=limits.space;omega
  have growth:H≤base U:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right within 1) _)
  have cap:2*base U*(Q+1)+base U+public_ U≤P:=pay U
  have abs:2*H*(Q+1)≤P:=by
    have:=Nat.mul_le_mul_right (Q+1) (Nat.mul_le_mul_left 2 growth);omega
  obtain ⟨t,m,price,returned,stored⟩:=run_ x f M J W T gr
  let R:=max 1 (x.totalTariff K h)
  have oneR:1≤R:=le_max_left ..
  have tail:x.totalTariff K h≤R:=le_max_right ..
  have unit:1≤((Q+1:ℕ):ℝ)*R:=one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1≤Q+1 by omega)) oneR
  have tariff:x.priceSum K T≤((Q+1:ℕ):ℝ)*R:=(x.bounded_price K h T Q limits.time).trans
    (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg _))
  have bill:1+x.priceSum K T≤2*(((Q+1:ℕ):ℝ)*R):=by rw [two_mul];exact add_le_add unit tariff
  have charged:(t:ℝ)≤(P:ℝ)*R:=by
    apply price.trans;apply (mul_le_mul_of_nonneg_left bill (Nat.cast_nonneg H)).trans
    calc (H:ℝ)*(2*(((Q+1:ℕ):ℝ)*R))=((2*H*(Q+1):ℕ):ℝ)*R:=by push_cast;ring
         _≤(P:ℝ)*R:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr abs) (zero_le_one.trans oneR)
  refine ⟨t,m,charged,returned.space (show H≤P by omega),certified x f m stored,?_,fun _ far=>returned.outside far⟩
  rw [scan_bound];exact Nat.mul_le_mul_right _ (show public_ U≤P by omega)

end Paper7.RegionHierarchy.Deployment.Ram
#print axioms Paper7.RegionHierarchy.Deployment.Ram.d4b
