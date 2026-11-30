import Paper7.AlgebraFrozenFrame

/-! Error propagation through all actual probes, the original
finite tuple menu and child products, and the full rational Hermite
origin assembly of one frozen node. -/

namespace Paper7.NativeShadow.Frozen

open NativeNetwork NativePackets NativeDeformation NativeMesh NativeCongruence NativeProbes NativeBudget Polynomial Finset
open scoped Polynomial BigOperators
attribute [local instance] Classical.propDecidable

variable {S A R:Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R] {N:Net A}
  (D:Order S A R) (G:Frozen S N)

noncomputable def assemble (p:ℕ) (y:(t:G.Point)→G.Probe→G.Choice p t→Fin 64→R) : R :=
  NativeHermite.recover value distinct (count (height (wires G.F.P) G.u)) (period G.a) (fun t=>
    retain (D.embed ∘ D.coeff ∘ G.probes t) (fun j=>∑β:G.Choice p t,∏g,y t j β g) _)

theorem probe_close (p:ℕ) (y:(t:G.Point)→G.Probe→G.Choice p t→Fin 64→R)
    (hy:∀t j β g,Close D.embed (G.index p t+1) (y t j β g) (D.embed (contraction (child D G p t j β g))))
    (t:G.Point) (j:G.Probe) :
    Close D.embed (G.index p t+1) (∑β:G.Choice p t,∏g,y t j β g)
      ((NativeHermite.chart (value t) (period G.a) (globalPoly G.F D.embed)).eval (D.embed (D.coeff (G.probes t j)))) := by
  let q:=G.index p t+1
  have step:=NativeWords.close_of_same D.embed q _ _ (same_probe D G p t j)
  have hsum:=sum_close D.embed univ _ _ (fun β (_:β∈(univ:Finset (G.Choice p t)))=>
    product D.embed univ _ _ (fun g _=>hy t j β g))
  rw [map_sum] at step
  have exact:=NativeCongruence.trans D.embed hsum step
  rw [←local_global G.F D.embed (D.coeff.comp D.base),eval_map,eval₂_at_apply]
  exact exact

theorem assemble_sound (p:ℕ) (y:(t:G.Point)→G.Probe→G.Choice p t→Fin 64→R)
    (hy:∀t j β g,Close D.embed (G.index p t+1) (y t j β g) (D.embed (contraction (child D G p t j β g)))) :
    Close D.embed (p+1) (assemble D G p y) (D.embed (contraction N)) := by
  let F:=globalPoly G.F D.embed
  let n:=count (a:=G.a) (u:=G.u) (height (wires G.F.P) G.u)
  let z (t:G.Point):G.Probe→A:=D.coeff ∘ G.probes t
  let L (t:G.Point) := NativeHermite.chart (value t) (period G.a) F
  let d:=wires G.F.P*(2^(G.a+1)-1)
  have dp:F.natDegree≤d:=degree _ _ _
  have deg : F.degree<↑(∑t:G.Point,n t) := F.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
    (dp.trans_lt (budget G.ha G.hu G.positive (height_budget (M:=wires G.F.P) G.hu))))
  have dL (t:G.Point) : (L t).natDegree<d+1 := by
    apply Nat.lt_succ_of_le
    have affine (x y:R) : (C x+C y*X).natDegree≤1 := (natDegree_add_le ..).trans
      (max_le (by rw [natDegree_C];omega) ((natDegree_C_mul_le ..).trans natDegree_X_le))
    exact (natDegree_comp_le ..).trans ((Nat.mul_le_mul dp (affine _ _)).trans (Nat.mul_one _).le)
  have recov := (NativeHermite.recovery value distinct n _ (period_ne G.a) F deg).trans (origin_value G.F D.embed)
  rw [←recov]
  apply NativeCongruence.origin D.embed (D.coeff.comp D.base) D.rational G.u_wires
  intro t k
  have sep : Separated (z t) := by intro i j hij;change IsUnit (D.coeff _-D.coeff _);rw [←map_sub];exact (G.separated t i j hij).map D.coeff
  have sepr : Separated (D.embed ∘ z t) := by intro i j hij;change IsUnit (D.embed _-D.embed _);rw [←map_sub];exact (sep i j hij).map D.embed
  have e:=NativeCongruence.probes D.embed (z t) sep (G.index p t+1)
    (fun j=>∑β:G.Choice p t,∏g,y t j β g) (fun j=>(L t).eval (D.embed (z t j)))
    (probe_close D G p y hy t) (n t) k
  have correct:=congrFun (retain_correct (D.embed ∘ z t) sepr (L t) (dL t) (n t)) k
  rw [show (fun j=>(L t).eval (D.embed (z t j)))=(fun j=>(L t).eval ((D.embed ∘ z t) j)) from rfl,correct] at e
  have rank : p+1+extra (wires G.F.P) t=G.index p t+1 := by unfold index;omega
  rw [rank];exact e

#print axioms probe_close
#print axioms assemble_sound

end Paper7.NativeShadow.Frozen
