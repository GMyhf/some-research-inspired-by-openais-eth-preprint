import Paper7.NormalBarrierWalshInversion
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! The true period subspace and the canonical minimum-rank quotient
are constructed from the original Boolean predicate. -/
noncomputable section
namespace Paper7.NormalBarrier.TraceSlices
open QuadraticVerifier Finset LinearMap
open scoped BigOperators Classical
variable {w r:ℕ} (C:X w→Bool)

def periods : Submodule F (X w) := ⨅f:↥(spectrum C),LinearMap.ker f.val
def dimension := Module.finrank F ((X w)⧸periods C)

theorem period_coords (v:X w) : v∈periods C ↔ ∀f∈spectrum C,f v=0 := by
  simp [periods]

theorem true_period (v:X w) : v∈periods C ↔ ∀x,C (x+v)=C x := by
  rw [period_coords]
  constructor
  · intro h x
    have eq:(2:ℤ)^w*(if C (x+v) then 1 else 0)=2^w*(if C x then 1 else 0):=by
      rw [←supported_inversion,←supported_inversion]
      apply sum_congr rfl;intro f hf;rw [map_add,h f hf,add_zero]
    have pos:(0:ℤ)<2^w:=by positivity
    cases a:C (x+v) <;> cases b:C x <;> simp_all
  · intro h f hf
    by_contra nz
    have move:=Equiv.sum_comp (Equiv.addRight v) (fun x:X w=>(if C x then (1:ℤ) else 0)*phase (f x))
    change (∑x:X w,(if C (x+v) then 1 else 0)*phase (f (x+v)))=walshCoeff C f at move
    simp only [h,map_add,phase_product,phase_neg _ nz,mul_one,mul_neg,Finset.sum_neg_distrib] at move
    change -walshCoeff C f=walshCoeff C f at move
    exact (mem_filter.mp hf).2 (by omega)

def identify := (Module.finBasis F ((X w)⧸periods C)).equivFun
def quotient : X w→ₗ[F]X (dimension C) := (identify C).toLinearMap.comp (periods C).mkQ

theorem quotient_onto : Function.Surjective (quotient C) :=
  (identify C).surjective.comp (periods C).mkQ_surjective

theorem quotient_kernel (x y:X w) : quotient C x=quotient C y ↔ x-y∈periods C := by
  change (identify C) ((periods C).mkQ x)=(identify C) ((periods C).mkQ y) ↔ _
  rw [(identify C).injective.eq_iff]
  exact Submodule.Quotient.eq _

def quotientBit (y:X (dimension C)) := C ((quotient_onto C y).choose)

theorem minimal_representation : C=quotientBit C ∘ quotient C := by
  funext x
  let y:=((quotient_onto C) (quotient C x)).choose
  have eq:quotient C y=quotient C x:=((quotient_onto C) (quotient C x)).choose_spec
  have peri: x-y∈periods C:=(quotient_kernel C x y).mp eq.symm
  have val:=(true_period C _).mp peri y
  change C x=C y
  simpa [add_comm y] using val

theorem smallest (L:X w→ₗ[F]X r) (g:X r→Bool) (eq:C=g ∘ L) : dimension C≤r := by
  have sub:LinearMap.ker L≤periods C:=by
    intro v h;rw [true_period];intro x;rw [eq];simp [map_add,LinearMap.mem_ker.mp h]
  have less:=Submodule.finrank_mono sub
  have whole:=(periods C).finrank_quotient_add_finrank (R:=F)
  have rank:=L.finrank_range_add_finrank_ker
  have upper:=Submodule.finrank_le (LinearMap.range L)
  change Module.finrank F ((X w)⧸periods C)≤r
  rw [show Module.finrank F (X r)=r from Module.finrank_fin_fun F] at upper
  omega

end Paper7.NormalBarrier.TraceSlices
#print axioms Paper7.NormalBarrier.TraceSlices.true_period
#print axioms Paper7.NormalBarrier.TraceSlices.minimal_representation
#print axioms Paper7.NormalBarrier.TraceSlices.smallest
