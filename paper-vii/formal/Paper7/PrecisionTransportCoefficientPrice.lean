import Paper7.PrecisionTransportPublicFrame
import Paper7.PrecisionTransportPublicArithmetic
import Paper7.NativeHermiteCommonCost

/-! Explicit file widths, public divisions and the number of Taylor
indices all obey a polynomial bound in the printed parameters. The
total charges include one call for each actual emitted numerator and
denominator and both complete scans of the public signed words. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile
open NativeMesh NativeDfsSchedule.Point.Menu NativeHermiteMachine NativeHermiteMachine.Mesh
  HermiteEmitter FinitePrecision CircuitLanguages ReductionLanguages
open scoped Classical BigOperators
theorem card (a u M:ℕ):Fintype.card (Index a u M)≤2^(a+1)*(h M u*u):=by
  have pts:Fintype.card (Points a u)≤2^(a+1):=by
    simpa only [ZMod.card] using Fintype.card_le_of_injective (fun t:Points a u=>t.val) Subtype.val_injective
  rw [Fintype.card_sigma];simp only [Fintype.card_fin]
  calc _≤∑_t:Points a u,h M u*u:=Finset.sum_le_sum (fun t _=>order_bound M t)
       _=Fintype.card (Points a u)*(h M u*u):=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
       _≤_:=Nat.mul_le_mul_right _ pts
theorem width_bound {a u M:ℕ} (i:Index a u M):bitWidth i≤commonWidth M a u:=by
  have lim:=Nat.mul_le_mul_left (outputWidth (2^(a+1)) (maxOrder M u) a) (order_bound M i.1)
  exact lim.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
theorem pole_height (a u M:ℕ) (small:u≤M):budget a u M≤commonWidth M a u:=by
  apply (budget_le small).trans
  have l:6*height M u*2^a≤8*height M u*2^a:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have r:4*M*(a+1)≤8*M*(a+1):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  unfold commonWidth;omega
def headerBound (a u M:ℕ):=8*(4*2^(a+1)+u+h M u+2*(h M u*u)+1)
def cellPrice (R W B C e A d S f:ℕ):=R+C*(R+1)^e+
  2*(W+1)*(A*(3*(W+1)+2)^d+3*(W+1)+2)+2*(S*(3*(B+W+1)+4)^f+3*(B+W+1)+4)+4*(W+B+1)
theorem cell_mono {r R w W b B:ℕ} (hr:r≤R) (hw:w≤W) (hb:b≤B) (C e A d S f:ℕ):cellPrice r w b C e A d S f≤cellPrice R W B C e A d S f:=by
  unfold cellPrice;gcongr
def nodePrice (a u M C e A d S f:ℕ):=∑i:Index a u M,cellPrice (source_ i).1 (bitWidth i) (budget a u M) C e A d S f
def priceEnvelope (Q W C e A d S f:ℕ):=2*Q*(4*Q)*cellPrice (8*(8*Q+Q+4*Q+8*Q+1)) W W C e A d S f
theorem all_scans (C e A d S f:ℕ):∃K k:ℕ,∀a u M:ℕ,u≤M→nodePrice a u M C e A d S f≤K*(M+2^a+a+u+1)^k:=by
  obtain ⟨B,v,wide⟩:=common_polynomial
  have env:PolyBound (fun n=>priceEnvelope n (B*(n+1)^v) C e A d S f):=by
    unfold priceEnvelope cellPrice
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,bound⟩:=env
  refine ⟨K,k,?_⟩;intro a u M sm
  let n:=M+2^a+a+u;let P:=B*(n+1)^v
  have w:commonWidth M a u≤P:=wide M a u sm
  have hl:2^a≤n:=((Nat.le_add_left _ M).trans (Nat.le_add_right _ a)).trans (Nat.le_add_right _ u)
  have m:M≤n:=((Nat.le_add_right _ (2^a)).trans (Nat.le_add_right _ a)).trans (Nat.le_add_right _ u)
  have U:u≤n:=Nat.le_add_left _ _
  have h_:h M u≤4*n:=by have z:=Nat.div_le_self (3*M+u-1) u;change (3*M+u-1)/u≤4*n;omega
  have ord:h M u*u≤4*n:=(order_size M u sm).trans (Nat.mul_le_mul_left 4 m)
  have points:2^(a+1)≤2*n:=by rw [pow_succ'];exact Nat.mul_le_mul_left 2 hl
  let R:=8*(8*n+n+4*n+8*n+1)
  have row (i:Index a u M):cellPrice (source_ i).1 (bitWidth i) (budget a u M) C e A d S f≤cellPrice R P P C e A d S f:=by
    have len: (source_ i).1≤R:=(wire_length i).trans (by unfold R;omega)
    have width_:= (width_bound i).trans w;have p:=(pole_height a u M sm).trans w
    exact cell_mono len width_ p C e A d S f
  have total:nodePrice a u M C e A d S f≤Fintype.card (Index a u M)*cellPrice R P P C e A d S f:=by
    simpa only [nodePrice,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>row i)
  have cards:=(card a u M).trans (Nat.mul_le_mul points ord)
  exact (total.trans (Nat.mul_le_mul_right _ cards)).trans (bound n)
end Paper7.NativeRow.PublicFile
#print axioms Paper7.NativeRow.PublicFile.all_scans
