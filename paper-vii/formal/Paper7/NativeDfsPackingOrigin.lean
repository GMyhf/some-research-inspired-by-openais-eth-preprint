import Paper7.NativeDfsOriginContraction

/-! The original Hermite identity needs only the actual packing and
its mesh bounds. Layout ownership and probe choices are separately
verified by the producer and do not enter this identity's premises. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.Packed
open NativeNetwork NativePackets NativeMesh NativeCauchy NativeBudget NativeShadow NativeDeformation TruncatedProbeMenu
open FinitePrecision NativeRationalLocalProgram Polynomial Finset
open scoped BigOperators Polynomial

variable {A R J:Type} [CommRing A] [CommRing R] [Algebra ℚ R] [Algebra Base A]
  {a u b:ℕ} {N:Net A} (F:NativeNetwork.Packing N a b) (ι:A→+*R)
local notation "M₀" => wires F.P
local notation "B" => rowWidth a u M₀
local notation "I" => Row a u M₀

noncomputable def entry (i:I):A:=(localPoly F i.1).coeff i.2.val

theorem graph_identity (ha:0<a) (hu:0<u) (positive:0<wires F.P) (u_wires:u≤wires F.P):
    ∑i:I,algebraMap ℚ R ((numerator i:ℚ)/(denominator i:ℚ))*ι (entry F i)=ι (contraction N):=by
  classical
  let P:=globalPoly F ι
  let n:=count (a:=a) (u:=u) (height M₀ u)
  have dp:P.natDegree≤M₀*(2^(a+1)-1):=degree _ _ _
  have deg:P.degree<↑(∑t:Points a u,n t):=P.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
    (dp.trans_lt (budget ha hu positive (height_budget (M:=M₀) hu))))
  have recover:=(NativeHermite.recovery value distinct n _ (period_ne a) P deg).trans (origin_value F ι)
  rw [←recover,Fintype.sum_sigma];unfold NativeHermite.recover
  apply sum_congr rfl;intro t _;apply sum_congr rfl;intro j _
  have c:=original_bounds u_wires (⟨t,j⟩:I)
  have same:=congrArg (fun V:R[X]=>V.coeff j.val) (local_global F ι (algebraMap Base A) t)
  dsimp only at same
  rw [coeff_map] at same
  change algebraMap ℚ R _ * ι ((localPoly F t).coeff j.val)=_
  rw [←c.2.2.2.1,same];rfl

theorem graph_scaled (ha:0<a) (hu:0<u) (positive:0<wires F.P) (u_wires:u≤wires F.P) (inj:Function.Injective ι)
    (comm:ι.comp (algebraMap Base A)=(algebraMap ℚ R).comp rationalMap):
    (∑i:I,localized B (oriented (numerator i) (denominator i)) (denominator i).natAbs • entry F i)=
      (2:Base)^B • contraction N:=by
  classical
  have scalar (z:Base):ι (algebraMap Base A z)=algebraMap ℚ R (rationalMap z):=RingHom.congr_fun comm z
  apply inj
  simp only [map_sum,Algebra.smul_def,map_mul,scalar,map_pow,map_ofNat]
  have term (i:I):algebraMap ℚ R (rationalMap (localized B (oriented (numerator i) (denominator i)) (denominator i).natAbs))=
      (2:R)^B*algebraMap ℚ R ((numerator i:ℚ)/(denominator i:ℚ)):=by
    have H:=original_bounds u_wires i
    rw [localized_rational _ _ _ (Int.natAbs_pos.mpr H.1) H.2.1,oriented_ratio,map_mul,map_pow,map_ofNat]
  simp only [term,mul_assoc,←Finset.mul_sum,graph_identity F ι ha hu positive u_wires]

theorem original_coordinate (ha:0<a) (hu:0<u) (positive:0<wires F.P) (u_wires:u≤wires F.P) (inj:Function.Injective ι)
    (comm:ι.comp (algebraMap Base A)=(algebraMap ℚ R).comp rationalMap)
    (b:Module.Basis J Base A) (j:J) (p:ℕ) (xs:(i:I)→Word (p+extra M₀ i.1))
    (got:∀i,xs i=reduce (p+extra M₀ i.1) (b.repr (entry F i) j)):
    let acc:=∑i:I,multiplier B p (numerator i) (denominator i)*((xs i).val:Word (B+p))
    2^B∣acc.val ∧ publicShift p B acc=reduce p (b.repr (contraction N) j):=by
  classical
  let x:=fun i:I=>b.repr (entry F i) j
  have entries (i:I):multiplier B p (numerator i) (denominator i)*((xs i).val:Word (B+p))=
      reduce (B+p) (localized B (oriented (numerator i) (denominator i)) (denominator i).natAbs*x i):=by
    have H:=original_bounds u_wires i
    obtain ⟨r,hr⟩:=H.2.2.2.2
    exact rounded_row _ _ _ _ _ H.1 H.2.1 H.2.2.1 r hr _ _ (got i)
  have integral:=congrArg (fun z:A=>b.repr z j) (graph_scaled F ι ha hu positive u_wires inj comm)
  simp only [map_sum,map_smul,Finsupp.smul_apply,Finsupp.finset_sum_apply,smul_eq_mul] at integral
  dsimp only
  simp only [entries,←map_sum]
  rw [show (∑i:I,localized B (oriented (numerator i) (denominator i)) (denominator i).natAbs*x i)=
    (2:Base)^B*b.repr (contraction N) j from integral]
  exact PromisePrecision.scaled_word p B _
end Paper7.NativeDfsOrigin.Packed
#print axioms Paper7.NativeDfsOrigin.Packed.original_coordinate
