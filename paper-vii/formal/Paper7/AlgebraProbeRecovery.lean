import Paper7.AlgebraProbeBits
import Paper7.AlgebraFrozenOrigin

/-! A full native-root decoder using only the nonadaptive list of
high digits of complete numerical probes. Each word is rebuilt
coordinatewise before the genuine Lagrange and tapered Hermite rows. -/

namespace Paper7.ProbeAccess

open NativeShadow NativeNetwork NativePackets NativeMesh NativeCongruence NativeProbes NativeBudget Polynomial Finset ProbeBits
open scoped BigOperators Polynomial

attribute [local instance] Classical.propDecidable

variable {A S R I:Type} [CommRing A] [CommRing S] [CommRing R] [Algebra ℚ R] [Fintype I]
variable [Algebra TruncatedProbeMenu.Base A] (b:Module.Basis I TruncatedProbeMenu.Base A)

noncomputable def assembleWord (p h:ℕ) (answers:I→High p h→Bool) : A :=
  ∑i,((decode p h (answers i)).val:TruncatedProbeMenu.Base) • b i

theorem assembled (p h:ℕ) (q:NativeWords.Word A p) (fit:h≤p) (power:(2:NativeWords.Word A p)^h∣q) :
    NativeWords.reduce A p (assembleWord b p h (fun i=>read (coord b p i q) h))=q := by
  unfold assembleWord
  simp_rw [fun i=>decoded (coord b p i q) h fit (coord_power (coord b p i) power)]
  exact NativeWords.least_correct b p q

variable {N:Net A} (D:Order S A R) (G:Frozen S N)

noncomputable def word (p:ℕ) (t:G.Point) (j:G.Probe) :=
  NativeWords.reduce A (G.index p t+1) ((localPoly G.F t).eval (D.coeff (G.probes t j)))

abbrev Answers (p h:ℕ) := (t:G.Point)→G.Probe→I→High (G.index p t+1) h→Bool

noncomputable def asked (p h:ℕ) : Answers (I:=I) G p h :=
  fun t j i=>read (coord b _ i (word D G p t j)) h

noncomputable def recover (p h:ℕ) (reply:Answers (I:=I) G p h) : R :=
  NativeHermite.recover value distinct (count (height (wires G.F.P) G.u)) (period G.a) (fun t=>
    retain (D.embed ∘ D.coeff ∘ G.probes t) (fun j=>D.embed (assembleWord b _ h (reply t j))) _)

theorem recovered (p h:ℕ) (fit:∀t:G.Point,h≤G.index p t+1)
    (pw:∀t j,(2:NativeWords.Word A (G.index p t+1))^h∣word D G p t j) :
    Close D.embed (p+1) (recover b D G p h (asked b D G p h)) (D.embed (contraction N)) := by
  let F:=globalPoly G.F D.embed
  let m:=count (a:=G.a) (u:=G.u) (height (wires G.F.P) G.u)
  let z (t:G.Point):G.Probe→A:=D.coeff ∘ G.probes t
  let L (t:G.Point):=NativeHermite.chart (value t) (period G.a) F
  let d:=wires G.F.P*(2^(G.a+1)-1)
  have dp:F.natDegree≤d:=NativeDeformation.degree _ _ _
  have deg:F.degree<↑(∑t:G.Point,m t):=F.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
    (dp.trans_lt (budget G.ha G.hu G.positive (height_budget (M:=wires G.F.P) G.hu))))
  have dl (t:G.Point):(L t).natDegree<d+1 := by
    apply Nat.lt_succ_of_le
    have affine (x y:R) : (C x+C y*X).natDegree≤1 := (natDegree_add_le ..).trans
      (max_le (by rw [natDegree_C];omega) ((natDegree_C_mul_le ..).trans natDegree_X_le))
    exact (natDegree_comp_le ..).trans ((Nat.mul_le_mul dp (affine _ _)).trans (Nat.mul_one _).le)
  have hh:=(NativeHermite.recovery value distinct m _ (period_ne G.a) F deg).trans (origin_value G.F D.embed)
  rw [←hh]
  apply NativeCongruence.origin D.embed (D.coeff.comp D.base) D.rational G.u_wires
  intro t i
  have sep:Separated (z t):=by intro j k hjk;change IsUnit (D.coeff _-D.coeff _);rw [←map_sub];exact (G.separated t j k hjk).map D.coeff
  have sep':Separated (D.embed ∘ z t):=by intro j k hjk;change IsUnit (D.embed _-D.embed _);rw [←map_sub];exact (sep j k hjk).map D.embed
  let y:=fun j=>D.embed (assembleWord b _ h (asked b D G p h t j))
  have near (j:G.Probe):Close D.embed (G.index p t+1) (y j) ((L t).eval (D.embed (z t j))) := by
    have eq:=assembled b _ h (word D G p t j) (fit t) (pw t j)
    have same:=NativeWords.close_of_same D.embed (G.index p t+1) _ _ eq
    change Close D.embed _ _ ((NativeHermite.chart _ _ (globalPoly G.F D.embed)).eval _) 
    rw [←local_global G.F D.embed (D.coeff.comp D.base),eval_map,eval₂_at_apply];exact same
  have e:=NativeCongruence.probes D.embed (z t) sep (G.index p t+1) y _ near (m t) i
  have right:=congrFun (retain_correct (D.embed ∘ z t) sep' (L t) (dl t) (m t)) i
  rw [show (fun j=>(L t).eval (D.embed (z t j)))=(fun j=>(L t).eval ((D.embed ∘ z t) j)) from rfl,right] at e
  have rk:p+1+extra (wires G.F.P) t=G.index p t+1:=by unfold Frozen.index;omega
  rw [rk];exact e

abbrev Address (p h:ℕ) := (t:G.Point) × G.Probe × I × High (G.index p t+1) h

omit [CommRing A] [Algebra TruncatedProbeMenu.Base A] in
theorem query_count (p h U:ℕ) (hi:∀t:G.Point,G.index p t+1≤U) :
    Fintype.card (Address (I:=I) G p h)≤2^(G.a+1)*(wires G.F.P*(2^(G.a+1)-1)+1)*Fintype.card I*U := by
  have hc:Fintype.card G.Point≤2^(G.a+1) := by
    exact (Fintype.card_subtype_le _).trans_eq (by simp [FinitePrecision.Word])
  rw [Fintype.card_sigma]
  calc
    _≤∑_t:G.Point,((wires G.F.P*(2^(G.a+1)-1)+1)*(Fintype.card I*U)) := by
      apply sum_le_sum;intro t _
      rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      exact ((Fintype.card_subtype_le (fun j:Fin (G.index p t+1)=>h≤j.val)).trans_eq (Fintype.card_fin _)).trans (hi t)
    _=Fintype.card G.Point*((wires G.F.P*(2^(G.a+1)-1)+1)*(Fintype.card I*U)) := by simp
    _≤_ := by rw [Nat.mul_assoc,Nat.mul_assoc];exact Nat.mul_le_mul_right _ hc

#print axioms assembled
#print axioms recovered
#print axioms query_count

end Paper7.ProbeAccess
