import Paper7.AlgebraFrozenOrder
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! Exact block multihomogeneity of the lifted computation on its
whole original variable tables, through every child and every public
linear interpolation step. -/

namespace Paper7.NativeBlocks

open NativeShadow NativeNetwork NativeOrder TruncatedProbeMenu MvPolynomial Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {X S K I:Type} [CommRing S] [CommRing K] [Algebra Base S] [Algebra ℚ K] [Fintype I]
  (b:Module.Basis I Base S) (φ:S→+*K) (w:X→ℕ)

omit [Algebra Base S] [Algebra ℚ K] in
theorem mapped {P:(MvPolynomial X S)} {n:ℕ} (h:P.IsWeightedHomogeneous w n) : (map φ P).IsWeightedHomogeneous w n := by
  intro c hc;apply h;intro e
  rw [coeff_map,e,map_zero] at hc
  exact hc rfl

omit [Algebra ℚ K] in
theorem public_mul (v:K) {Q:(MvPolynomial X K)} {n:ℕ} (h:Q.IsWeightedHomogeneous w n) :
    (C v*Q).IsWeightedHomogeneous w n := by
  simpa only [zero_add] using (isWeightedHomogeneous_C w v).mul h

omit [Algebra ℚ K] in
theorem retained {s n:ℕ} (v:Fin s→K) (sep:NativeProbes.Separated v) (y:Fin s→(MvPolynomial X K))
    (hy:∀j,(y j).IsWeightedHomogeneous w n) (q:ℕ) (k:Fin q) :
    (NativeProbes.retain (C ∘ v) y q k).IsWeightedHomogeneous w n := by
  simp only [NativeProbes.retain,NativeProbes.interpolate,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul]
  apply IsWeightedHomogeneous.sum;intro i _
  rw [←NativeCongruence.basis_map (C:K→+*(MvPolynomial X K)) v sep,Polynomial.coeff_map,mul_comm]
  exact public_mul w _ (hy i)

variable {N:Net (MvPolynomial X S)}

theorem assemble_blocks (G:Frozen S N) (p:ℕ) (n:ℕ)
    (y:(t:G.Point)→G.Probe→G.Choice p t→Fin 64→(MvPolynomial X K))
    (hyp:∀t j,(∑β:G.Choice p t,∏g,y t j β g).IsWeightedHomogeneous w n) :
    (G.assemble (polyOrder b φ X) p y).IsWeightedHomogeneous w n := by
  unfold Frozen.assemble NativeHermite.recover
  apply IsWeightedHomogeneous.sum;intro t _
  apply IsWeightedHomogeneous.sum;intro k _
  change (C ((algebraMap ℚ K) _)*_).IsWeightedHomogeneous w n
  apply public_mul
  let z:=φ ∘ G.probes t
  have sep : NativeProbes.Separated z := by
    intro i j hij;change IsUnit (φ _-φ _);rw [←map_sub];exact (G.separated t i j hij).map φ
  have zn : (polyOrder b φ X).embed ∘ (polyOrder b φ X).coeff ∘ G.probes t=C ∘ z := by
    funext i;exact MvPolynomial.map_C φ _
  dsimp only [];rw [zn];exact retained w z sep _ (hyp t) _ _

omit [Algebra Base S] in
theorem contraction_blocks (N:Net (MvPolynomial X S)) (l:N.V→ℕ) (r:N.W→ℕ)
    (hl:∀v x,(N.lval v x).IsWeightedHomogeneous w (l v))
    (hr:∀v x,(N.rval v x).IsWeightedHomogeneous w (r v)) :
    (contraction N).IsWeightedHomogeneous w ((∑v,l v)+∑v,r v) := by
  unfold contraction
  apply IsWeightedHomogeneous.sum;intro x _
  exact (IsWeightedHomogeneous.prod univ _ l (fun v _=>hl v x)).mul
    (IsWeightedHomogeneous.prod univ _ r (fun v _=>hr v x))

theorem run_blocks {H p:ℕ} (T:Run (polyOrder b φ X) H p N) (l:N.V→ℕ) (r:N.W→ℕ)
    (hl:∀v x,(N.lval v x).IsWeightedHomogeneous w (l v))
    (hr:∀v x,(N.rval v x).IsWeightedHomogeneous w (r v)) :
    T.execute.IsWeightedHomogeneous w ((∑v,l v)+∑v,r v) := by
  induction T with
  | leaf p N small =>exact mapped φ w (contraction_blocks w N l r hl hr)
  | active p N _ G kids ih =>
    apply assemble_blocks b φ w G
    intro t j
    let O:=G.views t
    let old (g:Fin 64) : ChildOld G.F O g→ℕ:=Sum.elim (fun v=>l v.val) (fun v=>r v.val)
    let mass (g:Fin 64) := ∑v,old g v
    have total : (∑g,mass g)=(∑v,l v)+∑v,r v := by
      simp only [mass,old,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib]
      rw [←Fintype.sum_sigma',←Fintype.sum_sigma']
      exact congrArg₂ (·+·) ((Equiv.sigmaFiberEquiv O.rg).sum_comp l) ((Equiv.sigmaFiberEquiv O.cg).sum_comp r)
    rw [←total]
    apply IsWeightedHomogeneous.sum;intro β _
    apply IsWeightedHomogeneous.prod;intro g _
    let N':=G.child (polyOrder b φ X) p t j β g
    have hold (v:N'.V) (x:N'.E→Bool) : (N'.lval v x).IsWeightedHomogeneous w (old g v) := by
      rcases v with v|v
      · exact hl v.val _
      · exact hr v.val _
    have hnew (v:N'.W) (x:N'.E→Bool) : (N'.rval v x).IsWeightedHomogeneous w 0 :=
      isWeightedHomogeneous_C w _
    have h := ih t j β g (old g) (fun _=>0) hold hnew
    simpa only [sum_const_zero,add_zero,mass] using h

#print axioms assemble_blocks
#print axioms retained
#print axioms run_blocks

end Paper7.NativeBlocks
