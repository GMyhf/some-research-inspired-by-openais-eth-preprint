import NativeMomentReconstruction
import Mathlib.Algebra.Polynomial.BigOperators

/-! Integer Vandermonde decoding for one real source tile. The
denominator-cleared inverse rows are computed from a product of linear
polynomials. Even coordinate differences are harmless because the
actual source integers have already been recovered at their own width. -/
noncomputable section
namespace Paper7.FourCloneMoment
open Polynomial
open scoped Polynomial BigOperators

variable {d : ℕ} (coordinate : Fin d→ℕ)
def separator (i : Fin d) : ℤ[X] := ∏j ∈ Finset.univ.erase i,(X-C (coordinate j : ℤ))

theorem degree (i : Fin d) : (separator coordinate i).natDegree<d := by
  rw [separator,natDegree_prod _ _ (by intro j _;exact X_sub_C_ne_zero _)]
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  have h:=i.isLt
  omega

theorem separated (i k : Fin d) (hne : k≠i) : (separator coordinate i).eval (coordinate k : ℤ)=0 := by
  simp only [separator,eval_prod,eval_sub,eval_X,eval_C]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩) (sub_self _)

theorem diagonal (hd : Function.Injective coordinate) (i : Fin d) : (separator coordinate i).eval (coordinate i : ℤ)≠0 := by
  simp only [separator,eval_prod,eval_sub,eval_X,eval_C,Finset.prod_ne_zero_iff]
  intro j hj
  apply sub_ne_zero.mpr
  exact fun eq_=>Finset.ne_of_mem_erase hj (hd (Nat.cast_inj.mp eq_)).symm

def interpolate (i : Fin d) (w : Fin d→ℤ) := ∑b,(separator coordinate i).coeff b.val*w b
def integerMoments (mass : Fin d→ℤ) (b : Fin d) : ℤ := ∑i,mass i*(coordinate i : ℤ)^b.val

theorem one (i : Fin d) (mass : Fin d→ℤ) :
    interpolate coordinate i (integerMoments coordinate mass) =
      mass i*(separator coordinate i).eval (coordinate i : ℤ) := by
  unfold interpolate integerMoments
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have scale (j : Fin d) : (∑b : Fin d,(separator coordinate i).coeff b.val*(mass j*(coordinate j:ℤ)^b.val)) =
      mass j*(separator coordinate i).eval (coordinate j : ℤ) := by
    rw [Polynomial.eval_eq_sum_range' (degree coordinate i),←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  simp_rw [scale]
  rw [Finset.sum_eq_single i]
  · intro j _ ne;rw [separated coordinate i j ne,mul_zero]
  · simp

def raw (base:ℤ) (background : Fin d→ℤ) (mass:Fin d→ℤ) (b:Fin d) :=
  background b+base*integerMoments coordinate mass b
def bit (v:Bool) : ℤ:=if v then 1 else 0
def recover (background read : Fin d→ℤ) (i : Fin d) := decide (interpolate coordinate i (fun b=>read b-background b)≠0)

theorem decode (hd : Function.Injective coordinate) (base:ℤ) (hb:base≠0) (background : Fin d→ℤ) (sigma:Fin d→Bool) :
    recover coordinate background (raw coordinate base background (bit ∘ sigma))=sigma := by
  funext i
  have eq_ : interpolate coordinate i (fun b=>raw coordinate base background (bit ∘ sigma) b-background b)=
      base*(bit (sigma i)*(separator coordinate i).eval (coordinate i : ℤ)) := by
    simp only [raw,add_sub_cancel_left]
    have diag:=one coordinate i (bit ∘ sigma)
    simp only [Function.comp_apply] at diag
    rw [←diag]
    simp only [interpolate,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  simp only [recover,eq_]
  cases h:sigma i <;> simp [bit,hb,diagonal coordinate hd i]

end Paper7.FourCloneMoment
#print axioms Paper7.FourCloneMoment.decode
