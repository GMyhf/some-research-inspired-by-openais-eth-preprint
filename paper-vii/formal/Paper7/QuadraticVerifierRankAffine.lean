import Paper7.QuadraticVerifierRankRows
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-! Bundled affine coordinate parameterizations record the linear part of
each pivot substitution, as well as its actual value on all inputs. -/

namespace Paper7.QuadraticVerifier.RankReduction

def insertLin (h : Affine (n+1)) (p : Fin (n+1)) : X n →ₗ[F] X (n+1) where
  toFun x := p.insertNth (dot (h.erase p).l x) x
  map_add' x y := by
    ext i
    rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j,rfl⟩
    · simp [dot,mul_add,Finset.sum_add_distrib]
    · simp
  map_smul' a x := by
    ext i
    rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j,rfl⟩
    · simp [dot,mul_left_comm,Finset.mul_sum]
    · simp

def fillMap (h : Affine (n+1)) (p : Fin (n+1)) : X n →ᵃ[F] X (n+1) where
  toFun := fill h p
  linear := insertLin h p
  map_vadd' x y := by
    ext i
    rcases Fin.eq_self_or_eq_succAbove p i with same | ⟨j,rfl⟩
    · subst i
      change fill h p (y+x) p=insertLin h p y p+fill h p x p
      simp only [fill,insertLin,Affine.eval,Fin.insertNth_apply_same,dot,Pi.add_apply,mul_add,Finset.sum_add_distrib,
        LinearMap.coe_mk,AddHom.coe_mk]
      abel
    · change fill h p (y+x) (p.succAbove j)=insertLin h p y (p.succAbove j)+fill h p x (p.succAbove j)
      simp [fill,insertLin]

def removeMap (p : Fin (n+1)) : X (n+1) →ₗ[F] X n where
  toFun x := x ∘ p.succAbove
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Paper7.QuadraticVerifier.RankReduction
