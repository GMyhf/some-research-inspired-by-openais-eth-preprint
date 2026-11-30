import Paper7.CircuitBlocksLocalRows

/-! A nonconstant affine binary test splits the actual coordinate
space into two complementary affine hyperplanes. A chosen nonzero
coordinate pivot supplies a constructive bijection on each side. -/

namespace Paper7.CircuitBlocks.Local
open QuadraticVerifier QuadraticVerifier.RankReduction QuadraticVerifier.SelectedIndex
open scoped BigOperators

def offset (h : Affine n) (b : Bool) : Affine n := {h with c:=h.c+bitEquiv b}

theorem offset_eval (h : Affine n) (b : Bool) (x : X n) :
    (offset h b).eval x=h.eval x+bitEquiv b := by simp only [offset,Affine.eval]; abel

def branchMap (h : Affine (k+1)) (pivot : Fin (k+1)) (b : Bool) :=
  fillMap (offset h b) pivot

theorem branch_value (h : Affine (k+1)) (pivot : Fin (k+1)) (hit : h.l pivot=1)
    (b : Bool) (x : X k) : h.eval (branchMap h pivot b x)=bitEquiv b := by
  have zero := fill_solution (offset h b) pivot hit x
  rw [offset_eval] at zero
  exact CharTwo.add_eq_zero.mp zero

def split (h : Affine (k+1)) (pivot : Fin (k+1)) (hit : h.l pivot=1) : Bool×X k ≃ X (k+1) where
  toFun z := branchMap h pivot z.1 z.2
  invFun x := (bitEquiv.symm (h.eval x),x∘pivot.succAbove)
  left_inv z := Prod.ext (by change bitEquiv.symm (h.eval (branchMap h pivot z.1 z.2))=z.1; rw [branch_value h pivot hit,Equiv.symm_apply_apply]) (remove_fill ..)
  right_inv x := by
    apply solution_fill (offset h _) pivot hit
    rw [offset_eval,Equiv.apply_symm_apply,CharTwo.add_self_eq_zero]

theorem branch_sum [AddCommMonoid A] (h : Affine (k+1)) (pivot : Fin (k+1)) (hit : h.l pivot=1)
    (f : X (k+1)→A) :
    (∑x,f x)=(∑x,f (branchMap h pivot false x))+(∑x,f (branchMap h pivot true x)) := by
  rw [←Equiv.sum_comp (split h pivot hit) f,Fintype.sum_prod_type,Fintype.sum_bool]
  exact add_comm .. 

noncomputable def mass (P : X n→Prop) : ℕ := Nat.card {x // P x}

theorem mass_eq (P : X n→Prop) [DecidablePred P] : mass P=∑x,if P x then 1 else 0 := by
  classical
  rw [mass,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]

theorem branch_mass (h : Affine (k+1)) (pivot : Fin (k+1)) (hit : h.l pivot=1)
    (P : X (k+1)→Prop) : mass P=mass (fun x => P (branchMap h pivot false x))+
      mass (fun x => P (branchMap h pivot true x)) := by
  classical
  simp only [mass_eq]
  exact branch_sum h pivot hit _

end Paper7.CircuitBlocks.Local
#print axioms Paper7.CircuitBlocks.Local.branch_value
#print axioms Paper7.CircuitBlocks.Local.branch_mass
