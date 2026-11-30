import Paper7.GlobalParityBinaryQuadratic

/-! The new binary coordinates are the old real and ξ coordinates in order.
No enumeration or arbitrary basis is used in this change of dimension. -/
noncomputable section
namespace Paper7.GlobalParityQuadraticCoordinates
open GlobalParityBinaryQuadratic
variable {K:Type} [Field K] [Algebra F K]
def pair {a:K} (c:K≃ₗ[F](Fin d→F)):Q a≃ₗ[F](Fin (d+d)→F) where
  toFun z:=Fin.append (c z.re) (c z.im)
  invFun f:=⟨c.symm (f∘Fin.castAdd d),c.symm (f∘Fin.natAdd d)⟩
  left_inv z:=by
    apply QuadraticAlgebra.ext
    · apply c.injective;rw [LinearEquiv.apply_symm_apply];funext j;exact Fin.append_left .. 
    · apply c.injective;rw [LinearEquiv.apply_symm_apply];funext j;exact Fin.append_right ..
  right_inv f:=by
    funext i;refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
      simp only [Fin.append_left,Fin.append_right,LinearEquiv.apply_symm_apply,Function.comp_apply]
  map_add' x y:=by
    funext i;refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
      simp only [Pi.add_apply,Fin.append_left,Fin.append_right,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,map_add]
  map_smul' k x:=by
    funext i;refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
      simp only [Pi.smul_apply,Fin.append_left,Fin.append_right,QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,map_smul,RingHom.id_apply]
def base:F≃ₗ[F](Fin 1→F) where
  toFun z:=fun _=>z
  invFun f:=f 0
  left_inv _:=rfl
  right_inv f:=by funext i;exact congrArg f (Subsingleton.elim _ _)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
theorem values (c:K≃ₗ[F](Fin d→F)) {a:K} (x:Q a):pair c x=Fin.append (c x.re) (c x.im):=rfl
theorem pivot (c:K≃ₗ[F](Fin d→F)) (a:K):pair c (next (a:=a))=Fin.append 0 (c a):=by
  rw [values];change Fin.append (c 0) (c a)=_;rw [map_zero]
omit [Algebra F K] in
theorem multiply (a:K) (x y:Q a):
    (x*y).re=x.re*y.re+a*x.im*y.im ∧ (x*y).im=x.re*y.im+x.im*y.re+x.im*y.im:=by
  constructor
  · rfl
  · rw [QuadraticAlgebra.im_mul,one_mul]
#print axioms pair
#print axioms pivot
end Paper7.GlobalParityQuadraticCoordinates
end
