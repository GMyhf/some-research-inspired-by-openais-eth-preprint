import Paper7.FinitePrecisionControlledCells
import Paper7.FinitePrecisionJointIndicator

/-! Gluing the actual arithmetic on all feasible low-residue classes.
The degree charge is independent of their count and of the number of
observations and sections taken within a block. -/

namespace Paper7.CorrelatedDegree

open MvPolynomial TruncatedProbeMenu NativeCauchy PromisePrecision FinitePrecision
open scoped BigOperators

def blockDegree (r q c : ℕ) : ℕ := r*q*2^c+r+2*q

variable {I S : Type} [Fintype I] (raw : I→S→Base)

theorem cellwise_degree (c q : ℕ) (hq : 0<q) {f : S→Word q} (hf : Cellwise raw c q f) :
    ∃v∈integralSpace raw (blockDegree (Fintype.card I) q c),∀s,reduce q (v s)=f s := by
  classical
  choose P hP using hf
  choose L hL eL using fun t=>integral_degree q (P t)
  choose Q hQ v ev rv using fun t : I→Word c=>joint_indicator raw c q hq t
  let R : MvPolynomial I ℚ := ∑t : I→Word c,Q t*(L t).map rationalMap
  let u : S→Base := fun s=>∑t : I→Word c,v t s*eval (fun i=>raw i s) (L t)
  refine ⟨u,(integral_mem raw _ u).mpr ⟨R,?_,?_⟩,?_⟩
  · apply totalDegree_finsetSum_le
    intro t _
    apply (totalDegree_mul _ _).trans
    have hr := (Finset.sup_mono (MvPolynomial.support_map_subset rationalMap (L t))).trans (hL t)
    have hm := hQ t
    unfold blockDegree
    calc
      _ ≤ Fintype.card I*(2^c*q)+(Fintype.card I+2*q-2) := Nat.add_le_add hm hr
      _ ≤ Fintype.card I*q*2^c+Fintype.card I+2*q := by
        rw [show Fintype.card I*(2^c*q)=Fintype.card I*q*2^c by ring]
        omega
  · intro s
    simp only [R,u,map_sum,map_mul,ev,←mapped_eval]
  · intro s
    dsimp only [u]
    rw [map_sum]
    simp only [map_mul,rv]
    let t0 : I→Word c := fun i=>reduce c (raw i s)
    have chosen : ∑t : I→Word c,
        (if (∀i,reduce c (raw i s)=t i) then (1:Word q) else 0)*
          reduce q (eval (fun i=>raw i s) (L t)) =
        reduce q (eval (fun i=>raw i s) (L t0)) := by
      rw [Finset.sum_eq_single t0]
      · simp [t0]
      · intro t _ ht
        have ne : ¬∀i,reduce c (raw i s)=t i := by
          intro h
          exact ht (funext (fun i=>(h i).symm))
        rw [if_neg ne,zero_mul]
      · simp
    rw [chosen,eL t0]
    exact hP t0 s (fun _=>rfl)

variable {J : Type}

omit [Fintype I] in
theorem substitute_integral (g : J→S→Base) (D E : ℕ)
    (hg : ∀j,g j∈integralSpace raw D) {v : S→Base} (hv : v∈integralSpace g E) :
    v∈integralSpace raw (D*E) := by
  choose Q hQ eQ using fun j=>(integral_mem raw D (g j)).mp (hg j)
  obtain ⟨P,hP,eP⟩ := (integral_mem g E v).mp hv
  apply (integral_mem raw (D*E) v).mpr
  refine ⟨eval₂Hom (C.comp (RingHom.id ℚ)) Q P,?_,?_⟩
  · exact (substitute_degree (RingHom.id ℚ) Q D hQ P).trans
      (by simpa only [mul_comm] using Nat.mul_le_mul_right D hP)
  · intro s
    rw [coe_eval₂Hom,eval_eval₂]
    have e : (eval (fun i=>rationalMap (raw i s))).comp (C.comp (RingHom.id ℚ))=RingHom.id ℚ := by
      apply RingHom.ext
      intro z
      simp
    rw [e]
    simpa only [eQ] using eP s

#print axioms cellwise_degree
#print axioms substitute_integral

end Paper7.CorrelatedDegree
