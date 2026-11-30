import Paper7.BooleanTop

/-! Each endpoint table is interpolated only in its actual incident ports.
No entire global table is hidden in a local gate. -/

namespace Paper7.PortPolynomial

open MvPolynomial BooleanSection
open scoped BigOperators Classical

variable {E V R : Type} [Fintype E] [Fintype V] [CommRing R]

abbrev Port (owner : E → V) (v : V) := {e : E // owner e=v}

noncomputable def localPolynomial (owner : E → V) (v : V) (table : (Port owner v → Bool) → R) :
    MvPolynomial E R := rename Subtype.val (interpolate table)

omit [Fintype V] in
theorem local_value (owner : E → V) (v : V) (table : (Port owner v → Bool) → R) (x : E → Bool) :
    eval (fun e => bitValue (x e)) (localPolynomial owner v table)=table (fun e => x e.val) := by
  rw [localPolynomial,eval_rename]
  exact congrFun (evaluate_interpolate table) (fun e => x e.val)

theorem interpolation_degree {I : Type} [Fintype I] (table : (I → Bool) → R) (i : I) :
    (interpolate table).degreeOf i≤1 := by
  apply (degreeOf_sum_le i Finset.univ _).trans
  apply Finset.sup_le
  intro u _
  exact (degreeOf_C_mul_le _ _ _).trans (BooleanMultilinear.selector_degree u i)

omit [Fintype V] in
theorem local_degree (owner : E → V) (v : V) (table : (Port owner v → Bool) → R) (e : E) :
    (localPolynomial owner v table).degreeOf e≤ if owner e=v then 1 else 0 := by
  by_cases he : owner e=v
  · rw [if_pos he]
    have hh := degreeOf_rename_of_injective (p:=interpolate table)
      (f:=fun e : Port owner v => e.val) Subtype.val_injective ⟨e,he⟩
    rw [localPolynomial,hh]
    exact interpolation_degree table ⟨e,he⟩
  · rw [if_neg he,localPolynomial,degreeOf_eq_sup]
    apply Finset.sup_le
    intro d hd
    obtain ⟨a,rfl,_⟩ := coeff_rename_ne_zero Subtype.val (interpolate table) d (mem_support_iff.mp hd)
    rw [Finsupp.mapDomain_notin_range]
    rintro ⟨i,hi⟩
    exact he (hi ▸ i.property)

noncomputable def side (owner : E → V) (table : ∀ v,(Port owner v → Bool) → R) :
    MvPolynomial E R := ∏ v, localPolynomial owner v (table v)

theorem side_value (owner : E → V) (table : ∀ v,(Port owner v → Bool) → R) (x : E → Bool) :
    eval (fun e => bitValue (x e)) (side owner table)=∏ v, table v (fun e => x e.val) := by
  simp only [side,map_prod,local_value]

theorem side_degree (owner : E → V) (table : ∀ v,(Port owner v → Bool) → R) (e : E) :
    (side owner table).degreeOf e≤1 := by
  apply (degreeOf_prod_le e Finset.univ _).trans
  calc
    _≤∑ v, if owner e=v then 1 else 0 := Finset.sum_le_sum (fun v _ => local_degree owner v (table v) e)
    _=1 := by simp

noncomputable def signedTable (owner : E → V) (table : ∀ v,(Port owner v → Bool) → R)
    (v : V) (x : Port owner v → Bool) : R := BooleanTop.sign x*table v x

theorem owned_sign (owner : E → V) (x : E → Bool) :
    (∏ v, BooleanTop.sign (R:=R) (fun e : Port owner v => x e.val))=BooleanTop.sign x := by
  rw [BooleanTop.sign,← (Equiv.sigmaFiberEquiv owner).prod_comp
    (fun e => if x e then (1:R) else -1),Fintype.prod_sigma]
  rfl

variable {W : Type} [Fintype W]

noncomputable def product (left : E → V) (right : E → W)
    (A : ∀ v,(Port left v → Bool) → R) (B : ∀ w,(Port right w → Bool) → R) :
    MvPolynomial E R := side left (signedTable left A)*side right B

theorem product_degree (left : E → V) (right : E → W)
    (A : ∀ v,(Port left v → Bool) → R) (B : ∀ w,(Port right w → Bool) → R) (e : E) :
    (product left right A B).degreeOf e≤2 :=
  (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (side_degree left _ e) (side_degree right B e))

theorem product_value (left : E → V) (right : E → W)
    (A : ∀ v,(Port left v → Bool) → R) (B : ∀ w,(Port right w → Bool) → R) (x : E → Bool) :
    eval (fun e => bitValue (x e)) (product left right A B)=
      BooleanTop.sign x*((∏ v,A v (fun e => x e.val))*∏ w,B w (fun e => x e.val)) := by
  simp only [product,map_mul,side_value,signedTable,Finset.prod_mul_distrib]
  rw [owned_sign,mul_assoc]

theorem top_contraction (left : E → V) (right : E → W)
    (A : ∀ v,(Port left v → Bool) → R) (B : ∀ w,(Port right w → Bool) → R) :
    coeff (BoxTop.exponent 1) (BooleanMultilinear.linearize (product left right A B))=
      ∑ x : E → Bool, (∏ v,A v (fun e => x e.val))*∏ w,B w (fun e => x e.val) :=
  BooleanTop.signed_values _ _ (product_value left right A B)

#print axioms local_value
#print axioms local_degree
#print axioms side_degree
#print axioms product_degree
#print axioms product_value
#print axioms top_contraction

end Paper7.PortPolynomial
