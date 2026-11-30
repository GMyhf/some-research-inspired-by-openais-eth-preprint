import Paper7.NativeMersenneAggregate

/-! The exact order of the sum of the very same nonzero subtable and
its nonvanishing in the original p-bit word at the stated clock. -/
noncomputable section
namespace Paper7.NativeMersenne
open FinitePrecision NativeCauchy TruncatedProbeMenu
open scoped BigOperators

theorem total_order {H:Type*} [Fintype H] (j:ℕ) (center t:Word (a+1))
    (atRow:Fin P→Fin (2^j-1)→Word (a+1)) (other:Fin P→H→Word (a+1))
    (cross_:∀p i,Odd (gap t (atRow p i))) (pos:0<2^j-1):
    let v:=total ℚ j center t atRow other
    v≠0 ∧ padicValRat 2 v=((P*(2^j-1)*(a+1):ℕ):ℤ):=by
  let k:ℕ:=2^j-1
  let r (p:Fin P) (i:Fin k):ℚ:=∑b:Fin (2*k),mode center t (atRow p i) 2 b.val (1:ℚ)
  let s (p:Fin P):ℚ:=∏h,fixedPin ℚ center t (other p h)
  have rr p i:r p i≠0 ∧ padicValRat 2 (r p i)=((a+1:ℕ):ℤ):=row_sum_order center t (atRow p i) (cross_ p i) (2*k) (by dsimp only [k];omega)
  have ss(p:Fin P):oddFraction (s p):=odd_prod _ _ (fun h _=>pinned_unit center t (other p h))
  have rn (p:Fin P):(∏i,r p i)≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>(rr p i).1)
  have pn(p:Fin P):(∏i,r p i)*s p≠0:=mul_ne_zero (rn p) (odd_nonzero (ss p))
  change (∏p,(∏i,r p i)*s p)≠0 ∧ _=_
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun p _=>pn p),?_⟩
  change padicValRat 2 (∏p,(∏i,r p i)*s p)=_
  rw [product_order _ _ (fun p _=>pn p)]
  calc
    _=∑_p:Fin P,((k*(a+1):ℕ):ℤ):=by
      apply Finset.sum_congr rfl;intro p _
      rw [padicValRat.mul (rn p) (odd_nonzero (ss p)),odd_order (ss p),add_zero,product_order _ _ (fun i _=>(rr p i).1)]
      simp only [fun i=>(rr p i).2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
    _= _:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,k,Nat.cast_mul,mul_assoc]

theorem map_total {R:Type*} [CommRing R] {H:Type*} [Fintype H] (φ:Base→+*R) (j:ℕ)
    (center t:Word (a+1)) (atRow:Fin P→Fin (2^j-1)→Word (a+1)) (other:Fin P→H→Word (a+1))
    (cross_:∀p i,Odd (gap t (atRow p i))):
    φ (total Base j center t atRow other)=total R j center t atRow other:=by
  unfold total;rw [map_prod];apply Finset.prod_congr rfl;intro p _
  rw [map_mul,map_prod,map_prod]
  congr 1
  · apply Finset.prod_congr rfl;intro i _;rw [map_sum]
    apply Finset.sum_congr rfl;intro b _;exact root_mode_map φ center t (atRow p i) (cross_ p i) _
  · apply Finset.prod_congr rfl;intro h _;simp only [fixedPin,apply_ite φ,root_probe_map,map_sub,map_one]

theorem sum_survives {H:Type*} [Fintype H] (j:ℕ) (center t:Word (a+1))
    (atRow:Fin P→Fin (2^j-1)→Word (a+1)) (other:Fin P→H→Word (a+1))
    (cross_:∀p i,Odd (gap t (atRow p i))) (pos:0<2^j-1) (precision:P*(2^j-1)*(a+1)<w):
    (∑β:Fin P→AddressOf (Fin (2*(2^j-1))) (2^j-1),tableValue (Word w) j center t atRow other β)≠0:=by
  rw [same_subtable]
  let v:=total Base j center t atRow other
  have rat:rationalMap v=total ℚ j center t atRow other:=map_total rationalMap j center t atRow other cross_
  obtain ⟨nz,ord⟩:=total_order j center t atRow other cross_ pos
  have small:padicValRat 2 (rationalMap v)<(w:ℤ):=by rw [rat,ord];exact_mod_cast precision
  rw [←map_total (reduce w) j center t atRow other cross_]
  exact original_word w (rat ▸ nz) small

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.sum_survives
