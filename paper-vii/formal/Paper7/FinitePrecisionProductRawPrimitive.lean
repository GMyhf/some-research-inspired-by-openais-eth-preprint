import Paper7.FinitePrecisionMarginalCircuit
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The E3 denominator in the independent raw entry variables has a
unit specialization over every coefficient ring. All its monomials have
the exact incidence degree, also after arbitrary coefficient reduction. -/
noncomputable section
namespace Paper7.ProductContraction.RawPrimitive
open MvPolynomial Finset
open scoped BigOperators Classical
variable {E V L U A I R S:Type} [Fintype E] [DecidableEq E]
variable [Fintype L] [DecidableEq L] [Fintype U] [DecidableEq U]
variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
variable [CommSemiring R] [CommSemiring S]

def entries (k:E→V) (put:Raw k A→I):Tables k A (MvPolynomial I R):=
  fun v x=>X (put ⟨v,x⟩)

def den (l:E→L) (u:E→U):MvPolynomial (RawPair l u A) R:=
  denominator l u (entries l Sum.inl) (entries u Sum.inr)

def num (l:E→L) (u:E→U):MvPolynomial (RawPair l u A) R:=
  numerator l u (entries l Sum.inl) (entries u Sum.inr)

def spike (k:E→V) (a:A) (i:Raw k A):R:=if i.2=fun _=>a then 1 else 0

def point (l:E→L) (u:E→U) (a:A):RawPair l u A→R:=Sum.elim (spike l a) (spike u a)

omit [Fintype V] in
theorem total_one (k:E→V) (put:Raw k A→I) (w:I→R) (a:A)
    (hw:∀i,w (put i)=spike k a i) (v:V):eval w (total ((entries k put) v))=1:=by
  simp only [total,map_sum,entries,eval_X,hw]
  simp [spike]

theorem side_one (k:E→V) (put:Raw k A→I) (w:I→R) (a:A)
    (hw:∀i,w (put i)=spike k a i):
    eval w (sideDen k (entries k put))=1:=by
  simp only [sideDen,map_prod,map_pow,total_one k put w a hw,one_pow,prod_const_one]

theorem one (l:E→L) (u:E→U) (a:A):eval (point l u a) (den (R:=R) l u)=1:=by
  rw [den,denominator,map_mul,side_one l Sum.inl _ a (fun _=>rfl),side_one u Sum.inr _ a (fun _=>rfl),one_mul]

theorem nonzero [Nontrivial R] (l:E→L) (u:E→U) (a:A):den (A:=A) (R:=R) l u≠0:=by
  intro zero;have h:=one (R:=R) l u a;rw [zero,map_zero] at h;exact zero_ne_one h

omit [Fintype V] [DecidableEq A] in
theorem total_homogeneous (k:E→V) (put:Raw k A→I) (v:V):
    (total ((entries (R:=R) k put) v)).IsHomogeneous 1:=by
  apply IsHomogeneous.sum
  intro x _;exact isHomogeneous_X _ _

omit [DecidableEq A] in
theorem side_homogeneous (k:E→V) (put:Raw k A→I):
    (sideDen k (entries (R:=R) k put)).IsHomogeneous (sideLoss k):=by
  unfold sideDen sideLoss
  apply IsHomogeneous.prod
  intro v _
  simpa only [one_mul] using (total_homogeneous (R:=R) k put v).pow (Fintype.card (Ports k v)-1)

omit [DecidableEq A] in
theorem reduction (l:E→L) (u:E→U) (φ:R→+*S):
    MvPolynomial.map φ (den (A:=A) l u)=den l u:=by
  unfold den;rw [map_denominator]
  congr 1 <;>funext v x <;>exact map_X _ _

omit [Fintype L] [Fintype U] in
theorem numerator_reduction (l:E→L) (u:E→U) (φ:R→+*S):
    MvPolynomial.map φ (num (A:=A) l u)=num l u:=by
  unfold num;rw [map_numerator]
  congr 1 <;>funext v x <;>exact map_X _ _

def degree_ (E L U:Type) [Fintype E] [Fintype L] [Fintype U]:ℕ:=
  2*Fintype.card E-(Fintype.card L+Fintype.card U)

omit [DecidableEq A] in
theorem homogeneous (l:E→L) (u:E→U) (hl:∀v,0<Fintype.card (Ports l v))
    (hu:∀v,0<Fintype.card (Ports u v)):
    (den (A:=A) (R:=R) l u).IsHomogeneous (degree_ E L U):=by
  have eq:sideLoss l+sideLoss u=degree_ E L U:=by
    have a:=loss_count l hl;have b:=loss_count u hu;unfold degree_;omega
  rw [←eq]
  exact (side_homogeneous l Sum.inl).mul (side_homogeneous u Sum.inr)

end Paper7.ProductContraction.RawPrimitive
#print axioms Paper7.ProductContraction.RawPrimitive.one
#print axioms Paper7.ProductContraction.RawPrimitive.reduction
#print axioms Paper7.ProductContraction.RawPrimitive.homogeneous

