import Paper7.NativeDfsOriginContraction
import Paper7.AlgebraNativeFrozenWords

/-! For the original recursive children the finite-word interpolation
returns exactly the reduced integral local chart. The parent can
therefore use every child once at its own nominal precision. -/
noncomputable section
namespace Paper7.NativeDfsOrigin
open NativeNetwork NativePackets NativeMesh NativeCauchy NativeBudget NativeShadow NativeProbes NativeDeformation TruncatedProbeMenu
open FinitePrecision Polynomial Finset
open scoped BigOperators Polynomial
attribute [local instance] Classical.propDecidable
variable {A S R J:Type} [CommRing A] [CommRing S] [CommRing R] [Algebra ℚ R]
  {N:Net A} (D:Order S A R) (G:Frozen S N)

theorem local_degree (inj:Function.Injective D.embed) (t:G.Point):
    (localPoly G.F t).natDegree<wires G.F.P*(2^(G.a+1)-1)+1:=by
  rw [←natDegree_map_eq_of_injective inj,local_global G.F D.embed (D.coeff.comp D.base) t]
  let F:=globalPoly G.F D.embed
  have deg:F.natDegree≤wires G.F.P*(2^(G.a+1)-1):=degree _ _ _
  have affine (x y:R):(C x+C y*X).natDegree≤1:=
    (natDegree_add_le ..).trans (max_le (by rw [natDegree_C];omega) ((natDegree_C_mul_le ..).trans natDegree_X_le))
  apply Nat.lt_succ_of_le
  exact (natDegree_comp_le ..).trans ((Nat.mul_le_mul deg (affine _ _)).trans (Nat.mul_one _).le)

theorem child_local (inj:Function.Injective D.embed) (p:ℕ) (t:G.Point):
    let w:=G.index p t+1;let φ:=NativeWords.reduce A w;let z:=fun j:G.Probe=>φ (D.coeff (G.probes t j))
    let y:=fun j:G.Probe=>∑β:G.Choice p t,∏g:Fin 64,φ (contraction (G.child D p t j β g))
    NativeProbes.interpolate z y=(localPoly G.F t).map φ:=by
  classical
  let w:=G.index p t+1;let φ:=NativeWords.reduce A w;let z:=fun j:G.Probe=>φ (D.coeff (G.probes t j))
  have sep:Separated z:=by
    intro i j ne;change IsUnit (φ _-φ _);rw [←map_sub];exact (G.probe_separated D t i j ne).map φ
  let P:=(localPoly G.F t).map φ
  have deg:P.natDegree<wires G.F.P*(2^(G.a+1)-1)+1:=(natDegree_map_le ..).trans_lt (local_degree D G inj t)
  have y (j:G.Probe):(∑β:G.Choice p t,∏g:Fin 64,φ (contraction (G.child D p t j β g)))=P.eval (z j):=by
    have eq_:=G.same_probe D p t j
    rw [map_sum] at eq_;simp only [map_prod] at eq_
    rw [eq_];exact (eval₂_at_apply ..).symm.trans (eval_map ..).symm
  dsimp only
  rw [show (fun j:G.Probe=>∑β:G.Choice p t,∏g:Fin 64,φ (contraction (G.child D p t j β g)))=(fun j=>P.eval (z j)) from funext y]
  exact interpolate_exact z sep P deg

variable [Algebra Base A] [Fintype J]

theorem child_coordinate (inj:Function.Injective D.embed)
    (comm:D.embed.comp (algebraMap Base A)=(algebraMap ℚ R).comp rationalMap)
    (b:Module.Basis J Base A) (j:J) (p:ℕ):
    let m:=wires G.F.P;let B:=rowWidth G.a G.u m
    let x:=fun (i:Row G.a G.u m)=>
      let φ:=NativeWords.reduce A (G.index p i.1+1)
      let t:=i.1;let z:=fun k:G.Probe=>φ (D.coeff (G.probes t k))
      let y:=fun k:G.Probe=>∑β:G.Choice p t,∏g:Fin 64,φ (contraction (G.child D p t k β g))
      NativeFinite.coord b _ ((NativeProbes.interpolate z y).coeff i.2.val) j
    let acc:=∑i:Row G.a G.u m,multiplier B (p+1) (numerator i) (denominator i)*((x i).val:Word (B+(p+1)))
    2^B∣acc.val ∧ publicShift (p+1) B acc=reduce (p+1) (b.repr (contraction N) j):=by
  classical
  dsimp only
  simp_rw [child_local D G inj,coeff_map,NativeFinite.coord_reduce]
  let m:=wires G.F.P;let I:=Row G.a G.u m
  have indices (i:I):G.index p i.1+1=p+1+extra m i.1:=by dsimp only [Frozen.index,m];omega
  let B:=rowWidth G.a G.u m
  let v:=fun i:I=>b.repr (chartEntry G i) j
  have actual:=original_coordinate D G inj comm b j (p+1) (fun i=>reduce (p+1+extra m i.1) (v i)) (fun _=>rfl)
  have same:(∑i:I,multiplier B (p+1) (numerator i) (denominator i)*((reduce (G.index p i.1+1) (v i)).val:Word (B+(p+1))))=
      ∑i:I,multiplier B (p+1) (numerator i) (denominator i)*((reduce (p+1+extra m i.1) (v i)).val:Word (B+(p+1))):=by
    apply sum_congr rfl;intro i _
    exact congrArg (fun w=>multiplier B (p+1) (numerator i) (denominator i)*((reduce w (v i)).val:Word (B+(p+1)))) (indices i)
  rw [←same] at actual
  exact actual
end Paper7.NativeDfsOrigin
#print axioms Paper7.NativeDfsOrigin.child_coordinate
