import Paper7.NativeMersenneWords

/-! A whole subtable of independently chosen weak compositions survives
in one and the same word precision. Each factor uses its own original
grid addresses and its opposite-group pins, with no assumed nonzero
values. -/
noncomputable section
namespace Paper7.NativeMersenne
open FinitePrecision NativeCauchy TruncatedProbeMenu
open scoped BigOperators

def tableValue (R:Type*) [CommRing R] {H:Type*} [Fintype H] (j:ℕ)
    (center t:Word (a+1)) (atRow:Fin P→Fin (2^j-1)→Word (a+1)) (other:Fin P→H→Word (a+1))
    (β:Fin P→AddressOf (Fin (2*(2^j-1))) (2^j-1)):R:=
    ∏p,packet R center t (atRow p) Fin.val (labelFor (β p)) (other p)

theorem whole_word {H:Type*} [Fintype H] (j:ℕ) (center t:Word (a+1))
    (atRow:Fin P→Fin (2^j-1)→Word (a+1)) (other:Fin P→H→Word (a+1))
    (β:Fin P→AddressOf (Fin (2*(2^j-1))) (2^j-1))
    (cross_:∀p i,Odd (gap t (atRow p i))) (size:a+2≤2^j-1) (precision:3*P*(2^j-1)^2<w):
    tableValue (Word w) j center t atRow other β≠0:=by
  let k:ℕ:=2^j-1
  let loc:=tableValue Base j center t atRow other β
  let fit (p:Fin P):ℚ:=packet ℚ center t (atRow p) Fin.val (labelFor (β p)) (other p)
  have nz (p:Fin P):fit p≠0:= (packet_bound j center t (atRow p) (other p) (β p) (cross_ p) size).1
  have small (p:Fin P):padicValRat 2 (fit p)≤((3*k^2:ℕ):ℤ):=
    (packet_bound j center t (atRow p) (other p) (β p) (cross_ p) size).2
  have q:rationalMap loc=∏p,fit p:=by
    simp only [loc,tableValue,fit,map_prod,fun p=>map_packet rationalMap center t (atRow p) Fin.val (labelFor (β p)) (other p) (cross_ p)]
  have pos:rationalMap loc≠0:=q ▸ Finset.prod_ne_zero_iff.mpr (fun p _=>nz p)
  have below:padicValRat 2 (rationalMap loc)<(w:ℤ):=by
    rw [q,product_order _ _ (fun p _=>nz p)]
    apply (Finset.sum_le_sum (fun p _=>small p)).trans_lt
    change 3*P*k^2<w at precision
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Nat.cast_mul] using
      (show ((P*(3*k^2):ℕ):ℤ)<(w:ℤ) by exact_mod_cast (by nlinarith [precision]:(P*(3*k^2):ℕ)<w))
  have end_:=original_word w pos below
  simpa only [loc,tableValue,map_prod,fun p=>map_packet (reduce w) center t (atRow p) Fin.val (labelFor (β p)) (other p) (cross_ p)] using end_

theorem table_count (P k:ℕ) (pos:0<k):
    Fintype.card (Fin P→AddressOf (Fin (2*k)) k)=((3*k-1).choose k)^P ∧
    2^(P*k)≤Fintype.card (Fin P→AddressOf (Fin (2*k)) k) ∧
    Fintype.card (Fin P→AddressOf (Fin (2*k)) k)≤2^(P*(3*k-1)):=by
  rw [Fintype.card_fun,Fintype.card_fin]
  obtain ⟨lo,hi⟩:=count_bounds k pos
  refine ⟨congrArg (·^P) (count_ k),?_,?_⟩
  · rw [Nat.mul_comm P k,pow_mul];exact Nat.pow_le_pow_left lo P
  · rw [Nat.mul_comm P _,pow_mul];exact Nat.pow_le_pow_left hi P

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.whole_word
#print axioms Paper7.NativeMersenne.table_count
