import Paper7.AlgebraHermiteBasis
import Paper7.AlgebraTaperedLoss
import Paper7.FinitePrecisionNativeCrossing

/-! The actual masks E_t agree with the punctured mesh products, and
their scaled charts and truncated reciprocals lie in the odd order. -/

namespace Paper7.NativeChart

open NativeCauchy NativeMesh NativePole TruncatedProbeMenu Polynomial Finset
open scoped Polynomial BigOperators

variable {a u : ℕ}

theorem gap_value (t q:Points a u) : value t-value q=(gap t.val q.val:ℚ) := by
  unfold value node gap;push_cast;ring

theorem mask_zero (t:Points a u) (h:ℕ) :
    (NativeBasis.mask value (count h) t).eval 0=originMultiplier (NativePackets.origin a) t.val h u := by
  classical
  let o:=NativePackets.origin a
  let w (q:FinitePrecision.Word (a+1)) := ((gap o q:ℚ)/(gap t.val q:ℚ))^taper o h u q
  let em : Points a u ↪ FinitePrecision.Word (a+1) := ⟨Subtype.val,Subtype.val_injective⟩
  let T := (univ.erase t).map em
  have incl : T⊆punctured o t.val := by
    intro q hq;obtain ⟨b,hb,rfl⟩:=mem_map.mp hq
    exact mem_erase.mpr ⟨fun e=>(mem_erase.mp hb).1 (Subtype.ext e),mem_erase.mpr ⟨b.property.1,mem_univ _⟩⟩
  have unit (q) (hq:q∈punctured o t.val) (hn:q∉T) : w q=1 := by
    have h0 := (mem_erase.mp (mem_erase.mp hq).2).1
    have ht := (mem_erase.mp hq).1
    have lv : u≤level o q := by
      by_contra! z
      let b:Points a u:=⟨q,h0,z⟩
      exact hn (mem_map.mpr ⟨b,mem_erase.mpr ⟨fun e=>ht (congrArg Subtype.val e),mem_univ _⟩,rfl⟩)
    simp [w,taper,Nat.sub_eq_zero_of_le lv]
  change _=∏q∈punctured o t.val,w q
  rw [←prod_subset incl unit,show (∏q∈T,w q)=∏q∈univ.erase t,w q.val from prod_map ..]
  rw [NativeBasis.mask,eval_prod]
  apply prod_congr rfl;intro q hq
  have neg : -value q=(gap o q.val:ℚ) := by unfold value node gap;dsimp [o];push_cast;ring
  simp only [eval_pow,NativeBasis.factor,eval_mul,eval_C,eval_sub,eval_X,zero_sub,neg,gap_value,w,count,div_eq_mul_inv,mul_comm]
  rfl

noncomputable def quotient (t q:Points a u) : Base :=
  (slope t.val q.val:Base)*Ring.inverse (oddGap t.val q.val:Base)

theorem ratio (t q:Points a u) (ne:t≠q) :
    rationalMap (quotient t q)=period a/(value t-value q) := by
  have diff : t.val≠q.val := fun e=>ne (Subtype.ext e)
  have hu := base_odd _ (oddGap_odd diff)
  have hi := congrArg rationalMap (Ring.inverse_mul_cancel _ hu)
  rw [map_mul,map_one,map_intCast] at hi
  have hn : (content t.val q.val:ℚ)≠0 := by exact_mod_cast (content_pos t.val q.val).ne'
  have g : (content t.val q.val:ℚ)*(oddGap t.val q.val:ℚ)=(gap t.val q.val:ℚ) := by exact_mod_cast gap_split t.val q.val
  have p : (content t.val q.val:ℚ)*(slope t.val q.val:ℚ)=period a := by unfold period;exact_mod_cast period_split t.val q.val
  rw [quotient,map_mul,map_natCast,gap_value]
  apply (eq_div_iff (by exact_mod_cast gap_ne diff)).mpr
  rw [←g,←p];linear_combination (content t.val q.val:ℚ)*(slope t.val q.val:ℚ)*hi

noncomputable def localMask (t:Points a u) (h:ℕ) : Base[X] :=
  ∏q∈univ.erase t,(1+C (quotient t q)*X)^count h q

theorem chart (t:Points a u) (h:ℕ) :
    (localMask t h).map rationalMap=(NativeBasis.mask value (count h) t).comp
        (NativeBasis.forward value t (period a)) := by
  rw [localMask,Polynomial.map_prod,NativeBasis.mask,Polynomial.prod_comp]
  apply prod_congr rfl;intro q hq
  have neq := (mem_erase.mp hq).1.symm
  have d : value t-value q≠0 := sub_ne_zero.mpr (fun e=>neq (distinct e))
  rw [Polynomial.map_pow,pow_comp];congr 1
  rw [Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,ratio t q neq,
    NativeBasis.factor,mul_comp,C_comp,sub_comp,X_comp,C_comp,NativeBasis.forward]
  have unit := congrArg (C:ℚ→+*ℚ[X]) (inv_mul_cancel₀ d)
  simp only [map_mul,map_sub,map_one] at unit
  rw [div_eq_mul_inv,map_mul]
  linear_combination -unit

noncomputable def piece (t:Points a u) (h j:ℕ) : Base[X] :=
  NativeBasis.cut (count h t) (X^j*NativeBasis.reciprocal (localMask t h) (count h t))

theorem piece_map (t:Points a u) (h j:ℕ) :
    (piece t h j).map rationalMap=NativeBasis.localPiece value (count h) t (period a) j := by
  unfold piece NativeBasis.localPiece NativeBasis.cut NativeBasis.reciprocal
  simp only [Polynomial.map_modByMonic _ ((monic_X (R:=Base)).pow _),Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_mul,Polynomial.map_sum,Polynomial.map_sub,Polynomial.map_one,chart]

theorem piece_degree (t:Points a u) (h j:ℕ) (pos:0<count h t) : (piece t h j).natDegree<count h t := by
  by_cases z:piece t h j=0
  · simpa only [z,natDegree_zero] using pos
  · apply (natDegree_lt_iff_degree_lt z).mpr
    exact (degree_modByMonic_lt _ ((monic_X (R:=Base)).pow _)).trans_eq (degree_X_pow _)

#print axioms mask_zero
#print axioms ratio
#print axioms chart
#print axioms piece_map
#print axioms piece_degree

end Paper7.NativeChart
