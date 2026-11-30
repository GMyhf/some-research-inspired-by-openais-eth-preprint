import Paper7.ReadoutWalsh
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Complex Parseval with finite coordinates and exact fibre counting.
These two estimates give the signed single-cut correlation inequality
for an arbitrary binary cross matrix of its *actual* rank. -/

noncomputable section
namespace Paper7.NormalBarrier.Fourier
open scoped BigOperators
open ReadoutForster QuadraticVerifier
abbrev Cube (I:Type*) := I→F

def relabel (I:Type*) [Fintype I] : Cube I≃X (Fintype.card I) :=
  Equiv.arrowCongr (Fintype.equivFin I) (Equiv.refl F)

def dot {I:Type*} [Fintype I] (x y:Cube I) : F := ∑i,x i*y i
def character {I:Type*} [Fintype I] (x y:Cube I) : ℝ := (phase (dot x y):ℤ)

theorem character_eq {I:Type*} [Fintype I] (x y:Cube I) :
    character x y= -walsh (relabel I x) (relabel I y) := by
  have changeOf : QuadraticVerifier.dot (relabel I x) (relabel I y)=dot x y :=
    Equiv.sum_comp (Fintype.equivFin I).symm (fun i => x i*y i)
  simp [character,walsh,changeOf]

theorem character_orthogonal (I:Type*) [Fintype I] [DecidableEq I] : Orthogonal (character (I := I)) := by
  intro i j
  simp only [character_eq,neg_mul_neg]
  rw [Equiv.sum_comp (relabel I) (fun k => walsh (relabel I i) k*walsh (relabel I j) k)]
  rw [walsh_orthogonal (Fintype.card I) (relabel I i) (relabel I j),←Fintype.card_congr (relabel I)]
  simp

def transform {I:Type*} [Fintype I] [DecidableEq I] (g:Cube I→ℂ) (v:Cube I) := ∑y,(character y v:ℂ)*g y

theorem complex_energy (I:Type*) [Fintype I] [DecidableEq I] (g:Cube I→ℂ) :
    (∑u,‖transform g u‖^2)=(Fintype.card (Cube I):ℝ)*∑y,‖g y‖^2 := by
  have re (u:Cube I) : (transform g u).re=∑y,character y u*(g y).re := by
    simp [transform,Complex.re_sum,Complex.mul_re]
  have im (u:Cube I) : (transform g u).im=∑y,character y u*(g y).im := by
    simp [transform,Complex.im_sum,Complex.mul_im]
  simp only [Complex.sq_norm,Complex.normSq_apply,←sq,re,im,Finset.sum_add_distrib,mul_add]
  rw [energy character (character_orthogonal I) (fun y => (g y).re),
    energy character (character_orthogonal I) (fun y => (g y).im)]

theorem fibre_le {A B:Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M:Cube A→ₗ[F]Cube B) (y:Cube B) :
    Nat.card {x:Cube A // M x=y}≤Nat.card (LinearMap.ker M) := by
  classical
  by_cases hit:∃x:Cube A,M x=y
  · obtain ⟨t,ht⟩ := hit
    let emb : {x:Cube A // M x=y}→LinearMap.ker M := fun x => ⟨x.val-t,by simp [LinearMap.mem_ker,x.property,ht]⟩
    apply Nat.card_le_card_of_injective emb
    intro x z eq; apply Subtype.ext
    exact sub_left_injective (congrArg Subtype.val eq)
  · haveI : IsEmpty {x:Cube A // M x=y} := ⟨fun x => hit ⟨x.val,x.property⟩⟩
    simp

def rank {A B:Type*} [Fintype A] [Fintype B] (M:Cube A→ₗ[F]Cube B) := Module.finrank F (LinearMap.range M)

theorem kernel_rank {A B:Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M:Cube A→ₗ[F]Cube B) :
    Nat.card (LinearMap.ker M)*2^rank M=Fintype.card (Cube A) := by
  classical
  letI := Fintype.ofFinite (LinearMap.ker M)
  have kr := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker M)
  rw [Nat.card_eq_fintype_card,kr,show Fintype.card F=2 from ZMod.card 2,←pow_add,Nat.add_comm]
  rw [rank,M.finrank_range_add_finrank_ker]
  simp [Cube,F]

theorem frequency_le {A B:Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M:Cube A→ₗ[F]Cube B) (g:Cube B→ℂ) :
    (∑x,‖transform g (M x)‖^2)≤(Nat.card (LinearMap.ker M):ℝ)*((Fintype.card (Cube B):ℝ)*∑y,‖g y‖^2) := by
  classical
  rw [←complex_energy,Finset.mul_sum,←Fintype.sum_fiberwise' M (fun v => ‖transform g v‖^2)]
  apply Finset.sum_le_sum; intro u _
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have bound := fibre_le M u
  rw [Nat.card_eq_fintype_card (α := {x:Cube A // M x=u})] at bound
  exact_mod_cast bound

theorem raw_correlation {A B:Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M:Cube A→ₗ[F]Cube B) (f:Cube A→ℂ) (g:Cube B→ℂ) :
    ‖∑x,f x*transform g (M x)‖^2≤
      (∑x,‖f x‖^2)*((Nat.card (LinearMap.ker M):ℝ)*((Fintype.card (Cube B):ℝ)*∑y,‖g y‖^2)) := by
  have tri := norm_sum_le Finset.univ (fun x => f x*transform g (M x))
  simp only [norm_mul] at tri
  exact (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => ‖f x‖) (fun x => ‖transform g (M x)‖)).trans (mul_le_mul_of_nonneg_left (frequency_le M g)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))))

end Paper7.NormalBarrier.Fourier

#print axioms Paper7.NormalBarrier.Fourier.raw_correlation
