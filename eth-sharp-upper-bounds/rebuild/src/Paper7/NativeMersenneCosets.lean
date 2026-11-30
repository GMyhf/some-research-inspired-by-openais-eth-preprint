import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Matrix.Permanent

/-! Factoring the sum over permutations fixes the rows on which a
perturbation is used. The permutations of all remaining indices give
their full factorial, even when two matrix columns coincide. -/
noncomputable section
namespace Paper7.NativeMersenne
open scoped BigOperators

theorem right_class {G:Type*} [Group G] (H:Subgroup G) (q:G⧸H) (h:H):
    QuotientGroup.mk (q.out*h.val : G)=q:=by
  have same:(QuotientGroup.mk q.out:G⧸H)=QuotientGroup.mk (q.out*h.val):=
    QuotientGroup.eq.mpr (by simpa only [inv_mul_cancel_left] using h.property)
  exact same.symm.trans (QuotientGroup.out_eq' q)

def cosets {G:Type*} [Group G] (H:Subgroup G):(G⧸H)×H≃G:=
  Equiv.ofBijective (fun z=>z.1.out*z.2.val) (by
    constructor
    · rintro ⟨q,h⟩ ⟨r,t⟩ eq
      change q.out*h.val=r.out*t.val at eq
      have same:q=r:=(right_class H q h).symm.trans ((congrArg QuotientGroup.mk eq).trans (right_class H r t))
      subst r;exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))
    · intro g
      let q:G⧸H:=QuotientGroup.mk g
      have mem:q.out⁻¹*g∈H:=QuotientGroup.eq.mp (show (QuotientGroup.mk q.out:G⧸H)=QuotientGroup.mk g from QuotientGroup.out_eq' q)
      exact ⟨(q,⟨q.out⁻¹*g,mem⟩),by change q.out*(q.out⁻¹*g)=g;simp⟩)

theorem multiple {G R:Type*} [Group G] [Fintype G] [CommSemiring R] (H:Subgroup G) [Fintype H] (f:G→R)
    (fixed:∀g (h:H),f (g*h.val)=f g): (Fintype.card H:R)∣∑g,f g:=by
  classical
  letI:=Fintype.ofFinite (G⧸H)
  refine ⟨∑q:G⧸H,f q.out,?_⟩
  rw [←(cosets H).sum_comp f,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro q _
  change (∑h:H,f (q.out*h.val))=_
  simp only [fixed,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem restrictions {α R:Type*} [Fintype α] [DecidableEq α] [CommSemiring R] (I:Finset α) (E:α→α→R):
    ((Fintype.card α-I.card).factorial:R)∣∑σ:Equiv.Perm α,∏i∈I,E i (σ i):=by
  classical
  let C:Type _:= {i:α//i∉I}
  let extend_:Equiv.Perm C→*Equiv.Perm α:=Equiv.Perm.ofSubtype
  let H:=extend_.range
  let v:Equiv.Perm α→R:=fun σ=>∏i∈I,E i (σ i)
  have unchanged (σ:Equiv.Perm α) (h:H):v (σ*h.val)=v σ:=by
    obtain ⟨r,eq⟩:=h.property
    apply Finset.prod_congr rfl;intro i hi
    change E i (σ (h.val i))=E i (σ i)
    rw [←eq]
    have id:extend_ r i=i:=Equiv.Perm.ofSubtype_apply_of_not_mem r (by simpa using hi)
    rw [id]
  have amount (n:ℕ) (sz:Fintype.card C=n):Fintype.card H=n.factorial:=by
    let e:Equiv.Perm C≃*H:=MonoidHom.ofInjective (f:=extend_) Equiv.Perm.ofSubtype_injective
    rw [←Fintype.card_congr e.toEquiv,Fintype.card_perm,sz]
  have cardC:Fintype.card C=Fintype.card α-I.card:=by
    change Fintype.card {i:α//¬i∈I}=_
    rw [Fintype.card_subtype_compl,Fintype.card_coe]
  rw [←amount _ cardC];exact multiple H v unchanged

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.restrictions
