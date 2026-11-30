import Paper7.PortPolynomial

/-! Expanding actual local endpoint factors gives one independent state
assignment per side. Pairing the two sides identifies the wire states. -/

namespace Paper7.PortExpansion

open PortPolynomial MvPolynomial
open scoped BigOperators Classical

variable {E V R : Type} [Fintype E] [Fintype V] [CommRing R]

noncomputable def assignment (owner : E → V) : (∀ v,Port owner v → Bool) ≃ (E → Bool) where
  toFun f e := f (owner e) ⟨e,rfl⟩
  invFun x _ e := x e.val
  left_inv f := by
    funext v p
    rcases p with ⟨e,he⟩
    subst v
    rfl
  right_inv _ := rfl

theorem owned_product (owner : E → V) (f : E → R) :
    (∏ v,∏ p : Port owner v,f p.val)=∏ e,f e := by
  rw [← (Equiv.sigmaFiberEquiv owner).prod_comp f,Fintype.prod_sigma]
  rfl

noncomputable def localFactor (owner : E → V) (v : V)
    (A : (Port owner v → Bool) → R) (basis : E → Bool → R) : R :=
  ∑ b,A b*∏ p : Port owner v,basis p.val (b p)

noncomputable def side (owner : E → V)
    (A : ∀ v,(Port owner v → Bool) → R) (basis : E → Bool → R) : R :=
  ∏ v,localFactor owner v (A v) basis

theorem side_expand (owner : E → V)
    (A : ∀ v,(Port owner v → Bool) → R) (basis : E → Bool → R) :
    side owner A basis=∑ x : E → Bool,(∏ v,A v (fun p => x p.val))*∏ e,basis e (x e) := by
  simp only [side,localFactor]
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (assignment owner)
  intro a
  simp only [Finset.prod_mul_distrib]
  have h (v : V) (p : Port owner v) : a v p=(assignment owner a) p.val := by
    rcases p with ⟨e,he⟩
    subst v
    rfl
  have hh (v : V) : a v=(fun p : Port owner v => (assignment owner a) p.val) := funext (h v)
  simp_rw [hh]
  exact congrArg ((∏ v,A v (fun p => (assignment owner a) p.val))*·)
    (owned_product owner (fun e => basis e ((assignment owner a) e)))

variable {W : Type} [Fintype W]

theorem both_expand (left : E → V) (right : E → W)
    (A : ∀ v,(Port left v → Bool) → R) (B : ∀ w,(Port right w → Bool) → R)
    (p q : E → Bool → R) :
    side left A p*side right B q=
      ∑ x : E → Bool,∑ y : E → Bool,
        ((∏ v,A v (fun e => x e.val))*(∏ w,B w (fun e => y e.val)))*
          ∏ e,p e (x e)*q e (y e) := by
  rw [side_expand,side_expand,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_mul_distrib]
  ring

#print axioms assignment
#print axioms owned_product
#print axioms side_expand
#print axioms both_expand

end Paper7.PortExpansion
