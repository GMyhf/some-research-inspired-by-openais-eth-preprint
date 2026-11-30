import Paper7.NativeDfsOriginBudget
import Paper7.AlgebraFrozenOrigin
import Paper7.AlgebraNativeWordCoordinates

/-! The exact origin identity is extracted from the original graph
deformation. Each sampled chart coefficient is needed only at its own
nominal word width, for every basis coordinate of the complete answer. -/
noncomputable section
namespace Paper7.NativeDfsOrigin
open NativeNetwork NativePackets NativeMesh NativeCauchy NativeBudget NativeShadow NativeDeformation TruncatedProbeMenu
open FinitePrecision NativeRationalLocalProgram Polynomial Finset
open scoped BigOperators Polynomial

variable {A S R J:Type} [CommRing A] [CommRing S] [CommRing R] [Algebra ℚ R] [Algebra Base A]
  {N:Net A} (D:Order S A R) (G:Frozen S N)
local notation "M₀" => wires G.F.P
local notation "B" => rowWidth G.a G.u M₀
local notation "I" => Row G.a G.u M₀

noncomputable def chartEntry (i:I):A:=(localPoly G.F i.1).coeff i.2.val

omit [Algebra Base A] in
theorem graph_identity:
    ∑i:I,algebraMap ℚ R ((numerator i:ℚ)/(denominator i:ℚ))*D.embed (chartEntry G i)=D.embed (contraction N):=by
  classical
  let F:=globalPoly G.F D.embed
  let n:=count (a:=G.a) (u:=G.u) (height M₀ G.u)
  have dp:F.natDegree≤M₀*(2^(G.a+1)-1):=degree _ _ _
  have deg:F.degree<↑(∑t:G.Point,n t):=F.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
    (dp.trans_lt (budget G.ha G.hu G.positive (height_budget (M:=M₀) G.hu))))
  have recover:=(NativeHermite.recovery value distinct n _ (period_ne G.a) F deg).trans (origin_value G.F D.embed)
  rw [←recover,Fintype.sum_sigma];unfold NativeHermite.recover
  apply sum_congr rfl;intro t _;apply sum_congr rfl;intro j _
  have c:=original_bounds G.u_wires (⟨t,j⟩:I)
  have same:=congrArg (fun V:R[X]=>V.coeff j.val) (local_global G.F D.embed (D.coeff.comp D.base) t)
  dsimp only at same
  rw [coeff_map] at same
  change algebraMap ℚ R _ * D.embed ((localPoly G.F t).coeff j.val)=_
  rw [←c.2.2.2.1,same];rfl

theorem graph_scaled (inj:Function.Injective D.embed)
    (comm:D.embed.comp (algebraMap Base A)=(algebraMap ℚ R).comp rationalMap):
    (∑i:I,localized B (oriented (numerator i) (denominator i)) (denominator i).natAbs • chartEntry G i)=
      (2:Base)^B • contraction N:=by
  classical
  have scalar (z:Base):D.embed (algebraMap Base A z)=algebraMap ℚ R (rationalMap z):=RingHom.congr_fun comm z
  apply inj
  simp only [map_sum,Algebra.smul_def,map_mul,scalar,map_pow,map_ofNat]
  have term (i:I):algebraMap ℚ R (rationalMap (localized B (oriented (numerator i) (denominator i)) (denominator i).natAbs))=
      (2:R)^B*algebraMap ℚ R ((numerator i:ℚ)/(denominator i:ℚ)):=by
    have H:=original_bounds G.u_wires i
    rw [localized_rational _ _ _ (Int.natAbs_pos.mpr H.1) H.2.1,oriented_ratio,map_mul,map_pow,map_ofNat]
  simp only [term,mul_assoc,←Finset.mul_sum,graph_identity D G]

theorem original_coordinate (inj:Function.Injective D.embed)
    (comm:D.embed.comp (algebraMap Base A)=(algebraMap ℚ R).comp rationalMap)
    (b:Module.Basis J Base A) (j:J) (p:ℕ) (xs:(i:I)→Word (p+extra M₀ i.1))
    (got:∀i,xs i=reduce (p+extra M₀ i.1) (b.repr (chartEntry G i) j)):
    let acc:=∑i:I,multiplier B p (numerator i) (denominator i)*((xs i).val:Word (B+p))
    2^B∣acc.val ∧ publicShift p B acc=reduce p (b.repr (contraction N) j):=by
  classical
  let x:=fun i:I=>b.repr (chartEntry G i) j
  have entries (i:I):multiplier B p (numerator i) (denominator i)*((xs i).val:Word (B+p))=
      reduce (B+p) (localized B (oriented (numerator i) (denominator i)) (denominator i).natAbs*x i):=by
    have H:=original_bounds G.u_wires i
    obtain ⟨r,hr⟩:=H.2.2.2.2
    exact rounded_row _ _ _ _ _ H.1 H.2.1 H.2.2.1 r hr _ _ (got i)
  have integral:=congrArg (fun z:A=>b.repr z j) (graph_scaled D G inj comm)
  simp only [map_sum,map_smul,Finsupp.smul_apply,Finsupp.finset_sum_apply,smul_eq_mul] at integral
  dsimp only
  simp only [entries,←map_sum]
  rw [show (∑i:I,localized B (oriented (numerator i) (denominator i)) (denominator i).natAbs*x i)=
    (2:Base)^B*b.repr (contraction N) j from integral]
  exact PromisePrecision.scaled_word p B _
end Paper7.NativeDfsOrigin
#print axioms Paper7.NativeDfsOrigin.original_coordinate
