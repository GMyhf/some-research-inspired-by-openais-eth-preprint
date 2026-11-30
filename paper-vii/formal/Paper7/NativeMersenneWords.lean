import Paper7.NativeMersenneValuation
import Paper7.NativeMersenneReduction
import Paper7.NativeMersenneHistograms

/-! The same functions compute each chosen packet in the localized
source, over the rationals, and in the original p-bit word ring. -/
noncomputable section
namespace Paper7.NativeMersenne
open NativeCauchy FinitePrecision TruncatedProbeMenu MvPolynomial
open scoped BigOperators

def fixedPin (R:Type*) [CommRing R] (center t d:Word m):R:=if t=d then probe R center t d 1 else 1-probe R center t d 1

def packet (R:Type*) [CommRing R] {I Z H:Type*} [Fintype I] [Fintype Z] [Fintype H] [DecidableEq I] [DecidableEq Z]
    (center t:Word (a+1)) (atRow:I→Word (a+1)) (index:Z→ℕ) (col:I→Z) (other:H→Word (a+1)):R:=
    rowSum col (fun i b=>mode center t (atRow i) 2 (index b) (1:R))*∏h,fixedPin R center t (other h)

theorem map_packet {R:Type*} [CommRing R] (φ:Base→+*R) {I Z H:Type*} [Fintype I] [Fintype Z] [Fintype H] [DecidableEq I] [DecidableEq Z]
    (center t:Word (a+1)) (atRow:I→Word (a+1)) (index:Z→ℕ) (col:I→Z) (other:H→Word (a+1))
    (odd_:∀i,Odd (gap t (atRow i))):
    φ (packet Base center t atRow index col other)=packet R center t atRow index col other:=by
  classical
  simp only [packet,rowSum,map_mul,map_prod,map_sum,apply_ite φ,map_zero,root_mode_map φ _ _ _ (odd_ _) _,
    fixedPin,map_sub,map_one,root_probe_map]

theorem packet_order {Z H:Type*} [Fintype Z] [DecidableEq Z] [Fintype H]
    (j:ℕ) (center t:Word (a+1)) (atRow:Fin (2^j-1)→Word (a+1)) (index:Z→ℕ)
    (col:Fin (2^j-1)→Z) (other:H→Word (a+1)) (cross_:∀i,Odd (gap t (atRow i))):
    let k:ℕ:=2^j-1
    let v:=packet ℚ center t atRow index col other
    v≠0 ∧ padicValRat 2 v=(k:ℤ)*(a+1)+(∑i,index (col i):ℕ)+(order k:ℤ)-∑b,(order (countOf col b):ℤ):=by
  have h:=exact_packet j center t atRow index col other (fun (_:Unit) (_:Z)=>(0:ℚ)) cross_
  dsimp only at h ⊢
  simpa only [pinned_rows,complementary_constant,packet,sourceRows,fixedPin,pinnedLocal] using h

theorem packet_bound {H:Type*} [Fintype H]
    (j:ℕ) (center t:Word (a+1)) (atRow:Fin (2^j-1)→Word (a+1)) (other:H→Word (a+1))
    (v:AddressOf (Fin (2*(2^j-1))) (2^j-1)) (cross_:∀i,Odd (gap t (atRow i)))
    (size:a+2≤2^j-1):
    let k:ℕ:=2^j-1;let W:=packet ℚ center t atRow Fin.val (labelFor v) other
    W≠0 ∧ padicValRat 2 W≤(3*k^2:ℕ):=by
  let k:ℕ:=2^j-1
  obtain ⟨nz,eq_⟩:=packet_order j center t atRow Fin.val (labelFor v) other cross_
  refine ⟨nz,?_⟩;dsimp only;rw [eq_]
  have sum_: (∑i,(labelFor v i).val)≤k*(2*k):=by
    calc _≤∑_i:Fin k,2*k:=Finset.sum_le_sum (fun i _=>(labelFor v i).isLt.le)
         _=k*(2*k):=by simp
  have small:=bounded_order k
  have mem:(0:ℤ)≤∑b,(order (countOf (labelFor v) b):ℤ):=Finset.sum_nonneg (fun _ _=>Int.natCast_nonneg _)
  change a+2≤k at size;have p:=Nat.mul_le_mul_left k size
  change (k:ℤ)*(a+1)+((∑i,(labelFor v i).val:ℕ):ℤ)+(order k:ℤ)-_≤((3*k^2:ℕ):ℤ)
  push_cast;have q:((∑i,(labelFor v i).val:ℕ):ℤ)≤(k:ℤ)*(2*k):=by exact_mod_cast sum_
  have q':(k:ℤ)*(a+2)≤(k:ℤ)^2:=by exact_mod_cast (p.trans_eq (pow_two k).symm)
  have b':(order k:ℤ)≤k:=by exact_mod_cast small
  nlinarith

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.packet_bound
#print axioms Paper7.NativeMersenne.map_packet
