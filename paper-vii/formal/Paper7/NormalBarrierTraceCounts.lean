import Paper7.NormalBarrierTraceSlices
import Paper7.NormalBarrierMajority

/-! Exact uniform slice counts for hidden quotients. Only the proof
uses the unknown quotient. The readout sees the original predicate. -/
noncomputable section
namespace Paper7.NormalBarrier.TraceSlices
open QuadraticVerifier Finset LinearMap
open scoped Classical BigOperators
variable {w r:ℕ}
def accepted {A:Type} [Fintype A] (C:A→Bool) : ℕ := ∑x:A,if C x then 1 else 0

section fibres
variable {A B:Type} [AddCommGroup A] [Module F A] [Fintype A]
  [AddCommGroup B] [Module F B] [Fintype B] (L:A→ₗ[F]B) (onto:Function.Surjective L)

def translate (t:A) : {x:A // L x=L t} ≃ LinearMap.ker L where
  toFun x:=⟨x.val-t,by simp [LinearMap.mem_ker,x.property]⟩
  invFun y:=⟨y.val+t,by simp [LinearMap.mem_ker.mp y.property]⟩
  left_inv x:=Subtype.ext (sub_add_cancel ..)
  right_inv y:=Subtype.ext (add_sub_cancel_right ..)

omit [Fintype B] in
include onto in
theorem every_fiber (b:B) : Fintype.card {x:A // L x=b}=Nat.card (LinearMap.ker L) := by
  obtain ⟨t,rfl⟩:=onto b
  rw [←Nat.card_eq_fintype_card];exact Nat.card_congr (translate L t)

include onto in
theorem uniform_sum (g:B→ℕ) : (∑x:A,g (L x))=Nat.card (LinearMap.ker L)*∑y:B,g y := by
  rw [←Fintype.sum_fiberwise' L g,Finset.mul_sum]
  apply sum_congr rfl;intro y _
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,every_fiber L onto];rfl

include onto in
theorem uniform_card : Fintype.card A=Nat.card (LinearMap.ker L)*Fintype.card B := by
  simpa using uniform_sum L onto (fun _=>1)

include onto in
theorem uniform_accept (g:B→Bool) :
    accepted (g ∘ L)*Fintype.card B=Fintype.card A*accepted g := by
  change (∑x:A,if g (L x) then 1 else 0)*_=_
  rw [uniform_sum L onto (fun y=>if g y then 1 else 0),uniform_card (B:=B) L onto]
  dsimp [accepted];ring
end fibres

variable (K:Type) [Field K] [Fintype K] [Algebra F K]

def sliceCount (C:X w→Bool) (b:K) := accepted (C ∘ probe K b)

theorem good_ratio (C:X w→Bool) (L:X w→ₗ[F]X r) (onto:Function.Surjective L)
    (g:X r→Bool) (factors:C=g ∘ L) (b:K) (good:b∉bad K L) :
    sliceCount K C b*2^w=Fintype.card K*accepted C := by
  rw [factors,sliceCount]
  have main:=uniform_accept L onto g
  have slice:=uniform_accept (L.comp (probe K b)) (slice_onto K L b good) g
  rw [card_cube,card_cube] at main;rw [card_cube] at slice
  change accepted ((g ∘ L) ∘ probe K b)*2^r=_ at slice
  apply Nat.eq_of_mul_eq_mul_right (show 0<2^r by positivity)
  calc
    _=(accepted ((g ∘ L) ∘ probe K b)*2^r)*2^w:=by ring
    _=(Fintype.card K*accepted g)*2^w:=by rw [slice]
    _=Fintype.card K*(accepted (g ∘ L)*2^r):=by rw [main];ring
    _=_:=by ring

theorem membership {C:X w→Bool} (L:X w→ₗ[F]X r) (y:X r) (g:K) (good:g∉bad K L)
    (inside:∀x,L x=y→C x=true) : ∃a:K,C (probe K g a)=true := by
  obtain ⟨a,same⟩:=slice_onto K L g good y
  exact ⟨a,inside _ same⟩

end Paper7.NormalBarrier.TraceSlices
#print axioms Paper7.NormalBarrier.TraceSlices.good_ratio
#print axioms Paper7.NormalBarrier.TraceSlices.membership
