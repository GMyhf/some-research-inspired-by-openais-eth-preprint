import Paper7.GlobalParityWitnessPolynomial
import Paper7.GlobalParityHankel
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Data.ZMod.Basic

/-! Actual one-witness filtered counts, including the zero exponent.
Every returned parity is a coordinate of the original support moment. -/
noncomputable section
namespace Paper7.GlobalParityCoordinates
open Finset
open scoped Classical BigOperators
abbrev F:=ZMod 2
theorem bit (z:F): z=0∨z=1:=by fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
variable {K:Type*} [Field K] [Algebra F K]
def count_ {I:Type*} (S:Finset I) (f:I→F):ℕ:=(S.filter (fun u=>f u=1)).card
theorem sum_bits {I:Type*} (S:Finset I) (f:I→F):((count_ S f:F))=∑u∈S,f u:=by
  change (((S.filter (fun u=>f u=1)).card:ℕ):F)=_
  calc
    _=∑_u∈S.filter (fun u=>f u=1),(1:F):=by simp
    _=_:=?_
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl;intro i _
  rcases bit (f i) with e|e <;> simp [e]
theorem parity {I:Type*} (S:Finset I) (g:I→K) (b:K→ₗ[F]F):
    ((count_ S (fun u=>b (g u)):F))=b (∑u∈S,g u):=by rw [sum_bits,map_sum]
theorem gb6 {M:ℕ} (S:Finset (Fin M)) (z:K) (b:K→ₗ[F]F):
    ((count_ S (fun i=>b (z^i.val)):F))=b ((GlobalParityWitnessPolynomial.characteristic S).eval z):=by
  rw [parity,GlobalParityWitnessPolynomial.evaluate]
def measured {W:Type*} [Fintype W] {m:ℕ} (a:W→K) (e:K≃ₗ[F](Fin m→F)) (j:ℕ) (i:Fin m):ℕ:=
  count_ univ (fun u=>e (a u^j) i)
theorem moment {W:Type*} [Fintype W] {m:ℕ} (a:W→K) (e:K≃ₗ[F](Fin m→F)) (j:ℕ):
    e.symm (fun i=>(measured a e j i:F))=GlobalParityHankel.moment a j:=by
  apply e.injective;rw [e.apply_symm_apply];ext i
  change (count_ _ _:F) = e (∑u,a u^j) i
  rw [sum_bits,map_sum];simp
theorem gb7 {W:Type*} [Fintype W] {m t:ℕ} (a:W→K) (unique_:Function.Injective a) (e:K≃ₗ[F](Fin m→F))
    (limit:Fintype.card W≤t):
    ∃readout:Fin (2*t-1)→Fin m→F,
      (∀j i,readout j i=(measured a e j.val i:F)) ∧
      ∀ht:0<t,(Matrix.of (fun i j:Fin t=>e.symm (readout ⟨i.val+j.val,by have:=i.isLt;have:=j.isLt;omega⟩))).rank=Fintype.card W:=by
  refine ⟨fun j i=>(measured a e j.val i:F),fun _ _=>rfl,?_⟩
  intro _
  have eq:Matrix.of (fun i j:Fin t=>e.symm (fun k=>(measured a e (i.val+j.val) k:F)))=GlobalParityHankel.hankel a t:=by
    ext i j;apply moment
  rw [eq];exact GlobalParityHankel.recovery a unique_ t limit

#print axioms gb6
#print axioms gb7
end Paper7.GlobalParityCoordinates
end
