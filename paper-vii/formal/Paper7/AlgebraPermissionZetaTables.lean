import Paper7.AlgebraPermissionZetaCounts

/-! Both side transforms on the whole physical hard table recover the
whole original soft table, and their signed inverses recover the hard
table over each commutative ring. -/
namespace Paper7.PermissionZetaTables
open Finset CopyCuts PermissionBalancedCut PermissionZetaCounts PermissionZetaMatrix
open scoped Matrix Classical
variable {N K:ℕ}{R:Type}[CommRing R](C:Fin N×Fin N→Bool)(root:Fin N)(copy:Fin K)
abbrev E (C:Fin N×Fin N→Bool)(c:Bool):={i:Edge N//C i.val=c}
noncomputable def tab (t:Target):Matrix (Side C false) (Side C true) R:=
  fun x y=>(value root copy (fill C x y) t:ℕ)

def point {I J:Type}[DecidableEq I][DecidableEq J](a:I)(b:J):Matrix I J R:=
  fun x y=>if x=a then if y=b then 1 else 0 else 0

theorem hard_sum:tab (R:=R) C root copy .hard=∑z:HC N,point (half C false z) (half C true z):=by
  ext x y;simp only [tab,hard,Nat.cast_sum,Matrix.sum_apply,point]
  apply sum_congr rfl;intro z _
  by_cases l:x=half C false z <;> by_cases r:y=half C true z <;> simp [l,r]

theorem soft_sum:tab (R:=R) C root copy .soft=
    ∑z:HC N,Matrix.of (fun x y=>Z (E C false) R x (half C false z)*Z (E C true) R y (half C true z)):=by
  ext x y;simp only [tab,soft,Nat.cast_sum,Matrix.sum_apply,Matrix.of_apply,(entries (R:=R) _ _).1]
  apply sum_congr rfl;intro z _
  by_cases l:Sub (half C false z) x <;> by_cases r:Sub (half C true z) y <;> simp [l,r]

theorem at_point {I J:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]
    (A:Matrix I I R)(B:Matrix J J R)(u:I)(v:J):A*point u v*Bᵀ=Matrix.of (fun x y=>A x u*B y v):=by
  ext x y
  simp [Matrix.mul_apply,point,Matrix.transpose_apply,mul_ite,ite_mul,Finset.sum_ite_eq']

theorem transform:tab (R:=R) C root copy .soft=Z (E C false) R*tab C root copy .hard*(Z (E C true) R)ᵀ:=by
  rw [hard_sum,soft_sum,Matrix.mul_sum,Matrix.sum_mul]
  apply sum_congr rfl;intro z _;exact (at_point ..).symm

theorem transpose_inverse (I:Type)[Fintype I][DecidableEq I]: (U I R)ᵀ*(Z I R)ᵀ=1 ∧ (Z I R)ᵀ*(U I R)ᵀ=1:=by
  rw [←Matrix.transpose_mul,←Matrix.transpose_mul,inverses.1,inverses.2,Matrix.transpose_one];exact ⟨rfl,rfl⟩

theorem undo {I J:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J](A:Matrix I J R)
    (L P:Matrix I I R)(M Q:Matrix J J R)(l:P*L=1)(r:M*Q=1):A=P*(L*A*M)*Q:=by
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,l,Matrix.one_mul,Matrix.mul_assoc,r,Matrix.mul_one]

theorem inverse:tab (R:=R) C root copy .hard=U (E C false) R*tab C root copy .soft*(U (E C true) R)ᵀ:=
  (undo (tab C root copy .hard) _ _ _ _ (inverses (I:=E C false) (R:=R)).2
    ((transpose_inverse (R:=R) (E C true)).2)).trans (congrArg (fun M=>U (E C false) R*M*(U (E C true) R)ᵀ) (transform C root copy).symm)

/-- Both proper equivalence classes contain precisely the same integral
or modular normal forms, including every candidate Smith form. -/
def equivalent {I J:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J](A D:Matrix I J R):Prop:=
    ∃L:(Matrix I I R)ˣ,∃U:(Matrix J J R)ˣ,A=(L:Matrix I I R)*D*(U:Matrix J J R)

noncomputable def transposeUnit (I:Type)[Fintype I][DecidableEq I](R:Type)[CommRing R]:(Matrix (Bits I) (Bits I) R)ˣ:=
  ⟨(Z I R)ᵀ,(U I R)ᵀ,(transpose_inverse _).2,(transpose_inverse _).1⟩

theorem trans {I J:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]{A B D:Matrix I J R}
    (h:equivalent A B)(g:equivalent B D):equivalent A D:=by
  obtain ⟨L,M,rfl⟩:=h;obtain ⟨P,Q,rfl⟩:=g;exact ⟨L*P,Q*M,by simp [Matrix.mul_assoc]⟩

theorem normal_forms (D:Matrix (Side C false) (Side C true) R):
    equivalent (tab C root copy .soft) D ↔ equivalent (tab C root copy .hard) D:=by
  have forward:equivalent (tab (R:=R) C root copy .soft) (tab C root copy .hard):=
    ⟨unit (E C false) R,transposeUnit (E C true) R,transform C root copy⟩
  have backward:equivalent (tab (R:=R) C root copy .hard) (tab C root copy .soft):=
    ⟨(unit (E C false) R)⁻¹,(transposeUnit (E C true) R)⁻¹,inverse C root copy⟩
  exact ⟨fun h=>trans backward h,fun h=>trans forward h⟩

theorem rank {F:Type} [Field F]:(tab (R:=F) C root copy .soft).rank=(tab (R:=F) C root copy .hard).rank:=by
  have bound {I J:Type}[Fintype I][Fintype J](L:Matrix I I F)(A:Matrix I J F)(B:Matrix J J F):
      (L*A*B).rank≤A.rank:=(Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm ((congrArg Matrix.rank (transform (R:=F) C root copy)).le.trans (bound ..))
    ((congrArg Matrix.rank (inverse (R:=F) C root copy)).le.trans (bound ..))

#print axioms transform
#print axioms inverse
#print axioms normal_forms
#print axioms rank
end Paper7.PermissionZetaTables
