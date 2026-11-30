import Paper7.FinitePrecisionMarkedBalance
import Paper7.FinitePrecisionMenuDirect
import Paper7.FinitePrecisionNativeProbes

/-! Full products, public running sums, completed integral deformations,
their coefficientwise root charts and finite-ring jet interpolation.
The global power is evaluated as the printed M/16. -/

namespace Paper7.MarkedSeats

open FinitePrecision NativePackets NativeCauchy NativeNetwork ModeLabels MarkerBatch MarkerGeometry MarkerHost SourceSeats Finset
open scoped BigOperators Polynomial

variable {a r b b₀ h n:ℕ} (q:Copies b ≃ Copies b₀ ⊕ (Fin h × Batch a))
  {R:Type} [CommRing R] (N:Net R) (base:Seat a r b₀ ≃ N.E)
  (l:N.V→SourceSeats.Word a r) (c:N.W→SourceSeats.Word a r)
  (baseCell:∀z:Seat a r b₀,(l (N.left (base z)),c (N.right (base z)))=cell z)

theorem batch_eight (ha:0<a) : 8∣Fintype.card (Batch a) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [batch_card,show 2^k.succ=2^k*2 from pow_succ ..]
  exact ⟨(2^k)^2,by ring⟩

include q in
theorem whole_exponent (i:Fin a) (hr:0<r) (half:b=2*b₀) (balanced:b₀*4=h*Fintype.card (Batch a)) :
    r*(wires (full a (pages a r b))/(16*r))=wires (full a (pages a r b))/16 := by
  let g:Fin r:=⟨0,hr⟩
  have v:=exact_marked q half balanced i g
  obtain ⟨k,hk⟩:=batch_eight (Nat.zero_lt_of_lt i.isLt)
  let rows:=Fintype.card (RowSlots (placement q i) g)
  have w:wires (full a (pages a r b))=16*(r*(rows*k)):=by rw [←v,hk];unfold rows;ring
  rw [w,show 16*(r*(rows*k))=(16*r)*(rows*k) by ring,
    Nat.mul_div_cancel_left _ (by positivity:0<16*r),mul_assoc 16 r (rows*k),
    Nat.mul_div_cancel_left _ (by decide:0<16)]

set_option maxHeartbeats 1000000 in
/-- Running prefixes may include an arbitrary selected subset of groups
and an arbitrary public finite set of full mode tuples. -/
theorem selected_sum (half:b=2*b₀) (balanced:b₀*4=h*Fintype.card (Batch a)) (i:Fin a)
    (t:FinitePrecision.Word (a+1)) (z:R) (φ:TruncatedProbeMenu.Base→+*R) (active:Active i.val t)
    {I:Type} (sel:Finset I) (β:I→SelectedRows.Address (symbols (r:=r) (b:=b) i) i.val n) (groups:Finset (Fin r)) :
    (2:R)^(groups.card*(wires (full a (pages a r b))/(16*r)))∣
      ∑u∈sel,∏g∈groups,contraction (SelectedRecurrence.childNet (symbols i) i.isLt t z (packed q N base)
        (ownership q N base l c baseCell i) (β u) g) := by
  classical
  apply dvd_sum;intro u _
  let e:=wires (full a (pages a r b))/(16*r)
  rw [show groups.card*e=∑_g∈groups,e by simp]
  rw [←prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun g _=>linear_return q N base l c baseCell half balanced i t z φ active (β u) g

set_option maxHeartbeats 1000000 in
include baseCell in
theorem integral_probe (half:b=2*b₀) (balanced:b₀*4=h*Fintype.card (Batch a)) (hr:0<r) (i:Fin a)
    (t:FinitePrecision.Word (a+1)) (z:R) (φ:TruncatedProbeMenu.Base→+*R) (active:Active i.val t) :
    (2:R)^(wires (full a (pages a r b))/16)∣deformation (packed q N base).P
      (leftValue (packed q N base)) (rightValue (packed q N base)) (weights (packed q N base).P t z) := by
  have raw:=MenuDirect.whole (symbols i) i.isLt t z (packed q N base)
    (ownership q N base l c baseCell i) (placement q i) (printed i) (graph_real q N base l c baseCell i) φ active
  simp_rw [exact_exponent q half balanced i] at raw
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,whole_exponent q i hr half balanced] using raw

theorem interpolate_power {j k:ℕ} (points values:Fin j→R) (v:∀i,(2:R)^k∣values i) :
    Polynomial.C ((2:R)^k)∣NativeProbes.interpolate points values := by
  apply dvd_sum;intro i _
  obtain ⟨c,hc⟩:=v i
  rw [hc,map_mul,mul_assoc];exact dvd_mul_right _ _

theorem jet_power {j k:ℕ} (points values:Fin j→R) (v:∀i,(2:R)^k∣values i) (q:ℕ) (i:Fin q) :
    (2:R)^k∣NativeProbes.retain points values q i := by
  obtain ⟨c,eq⟩:=interpolate_power points values v
  exact ⟨c.coeff i,by rw [NativeProbes.retain,eq,Polynomial.coeff_C_mul]⟩

theorem variable_probe (φ:TruncatedProbeMenu.Base→+*R) (center t x:FinitePrecision.Word (a+1)) :
    probe R[X] center t x Polynomial.X=localKernel R center t x := by
  have unit:IsUnit (oddDen center:R):=by simpa using (base_odd _ (denominator_odd_part center)).map φ
  rw [probe_eval,←map_local (Polynomial.C:R→+*R[X]) _ _ _ unit,Polynomial.eval_map,Polynomial.eval₂_C_X]

/-- Coefficientwise form for the actual formal chart in its
odd-localized coefficient ring. -/
theorem coefficient_power (P:R[X]) (k:ℕ) (d:(2:R[X])^k∣P) (i:ℕ) : (2:R)^k∣P.coeff i := by
  obtain ⟨c,hc⟩:=d
  refine ⟨c.coeff i,?_⟩
  rw [hc,show (2:R[X])^k=Polynomial.C ((2:R)^k) from by rw [map_pow,map_ofNat],Polynomial.coeff_C_mul]

#print axioms selected_sum
#print axioms integral_probe
#print axioms jet_power
#print axioms variable_probe

end Paper7.MarkedSeats
