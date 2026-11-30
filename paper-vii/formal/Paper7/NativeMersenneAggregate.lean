import Paper7.NativeMersenneSupport

/-! Summing precisely this subtable evaluates its homogeneous product at
one. The equality is a finite polynomial identity in every word ring. -/
noncomputable section
namespace Paper7.NativeMersenne
open Finset NativeCauchy FinitePrecision
open scoped BigOperators

theorem sum_rows {Z R:Type*} [Fintype Z] [DecidableEq Z] [CommSemiring R] (A:Fin k→Z→R):
    (∑v:AddressOf Z k,rowSum (labelFor v) A)=∏i,∑b,A i b:=by
  classical
  simp only [rowSum];rw [Finset.sum_comm,Fintype.prod_sum]
  apply Finset.sum_congr rfl;intro f _
  let v:AddressOf Z k:=⟨histogram f,(histogram_degree f).trans (Fintype.card_fin k)⟩
  have same:countOf f=countOf (labelFor v):=(histogram_eq_iff ..).mp (realizes v).symm
  rw [Finset.sum_eq_single v,if_pos same]
  · intro u _ diff
    have ne:countOf f≠countOf (labelFor u):=by
      intro eq_;apply diff;apply Subtype.ext;exact (realizes u).symm.trans ((histogram_eq_iff ..).mpr eq_).symm
    rw [if_neg ne]
  · simp

def total (R:Type*) [CommRing R] {H:Type*} [Fintype H] (j:ℕ)
    (center t:Word (a+1)) (atRow:Fin P→Fin (2^j-1)→Word (a+1)) (other:Fin P→H→Word (a+1)):R:=
    ∏p,(∏i,∑b:Fin (2*(2^j-1)),mode center t (atRow p i) 2 b.val (1:R))*∏h,fixedPin R center t (other p h)

theorem same_subtable (R:Type*) [CommRing R] {H:Type*} [Fintype H] (j:ℕ)
    (center t:Word (a+1)) (atRow:Fin P→Fin (2^j-1)→Word (a+1)) (other:Fin P→H→Word (a+1)):
    (∑β:Fin P→AddressOf (Fin (2*(2^j-1))) (2^j-1),tableValue R j center t atRow other β)=total R j center t atRow other:=by
  classical
  unfold tableValue total
  rw [←Fintype.prod_sum (f:=fun p v=>packet R center t (atRow p) Fin.val (labelFor v) (other p))]
  apply Finset.prod_congr rfl;intro p _
  simp only [packet,←Finset.sum_mul,sum_rows]

theorem geometric_unit {x:ℚ} (nx:x≠0) (even_:0<padicValRat 2 x) (n:ℕ) (positive:0<n):
    (∑b:Fin n,x^b.val)≠0 ∧ padicValRat 2 (∑b:Fin n,x^b.val)=0:=by
  obtain ⟨v,hv⟩:=Nat.exists_eq_succ_of_ne_zero positive.ne'
  subst n;rw [Fin.sum_univ_eq_sum_range,geom_sum_succ,add_comm]
  have xm:x∈localOrder:=even_.le
  have sm:(∑i∈Finset.range v,x^i)∈localOrder:=localOrder.sum_mem (fun _ _=>localOrder.pow_mem xm _)
  have gain:x*(∑i∈Finset.range v,x^i)=0∨padicValRat 2 1<padicValRat 2 (x*(∑i∈Finset.range v,x^i)):=by
    by_cases z:(∑i∈Finset.range v,x^i)=0
    · exact Or.inl (by rw [z,mul_zero])
    · right;rw [padicValRat.mul nx z];change 0≤padicValRat 2 _ at sm;simp only [padicValRat.one];omega
  simpa only [padicValRat.one] using dominant 1 _ one_ne_zero gain

theorem row_sum_order (center t d:Word (a+1)) (row:Odd (gap t d)) (n:ℕ) (positive:0<n):
    let v:=∑b:Fin n,mode center t d 2 b.val (1:ℚ)
    v≠0 ∧ padicValRat 2 v=(a+1:ℕ):=by
  let h:ℚ:=(distance t d:ℚ)⁻¹
  have fullrow:=row;obtain ⟨u,hu⟩:=row
  have ok:Odd (distance t d):=by refine ⟨u+2^a,?_⟩;rw [distance,hu,pow_succ];ring
  have ho:=odd_inv (odd_int ok);have hn:h≠0:=odd_nonzero ho;have h0:padicValRat 2 h=0:=odd_order ho
  have A:=amplitude_value center t
  have ratio_:2*h≠0:=mul_ne_zero (by norm_num) hn
  have level:0<padicValRat 2 (2*h):=by rw [padicValRat.mul (by norm_num:(2:ℚ)≠0) hn,h0,add_zero];exact by norm_num [show padicValRat 2 (2:ℚ)=1 from padicValRat.self (p:=2) (by decide)]
  obtain ⟨gn,g0⟩:=geometric_unit ratio_ level n positive
  have eq_:(∑b:Fin n,mode center t d 2 b.val (1:ℚ))=(amplitude center t*h)*∑b:Fin n,(2*h)^b.val:=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro b _
    rw [printed_mode center t d fullrow,pow_succ,mul_pow];unfold h;ring
  dsimp only;rw [eq_];have an:=mul_ne_zero A.1 hn
  refine ⟨mul_ne_zero an gn,?_⟩
  rw [padicValRat.mul an gn,padicValRat.mul A.1 hn,A.2,h0,g0,add_zero,add_zero]

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.same_subtable
#print axioms Paper7.NativeMersenne.row_sum_order
