import Paper7.NativeAKSIntrospection

namespace Paper7.NativeAKS
open Polynomial
open scoped BigOperators

variable {F:Type*} [Field F]

theorem linearProduct_degree (s:Finset ℕ):(linearProduct s:F[X]).natDegree≤s.card:=by
  have bound:=Polynomial.natDegree_prod_le (s:=s) (fun a=>(linear a:F[X]))
  simpa only [linearProduct,linear,natDegree_X_add_C,Finset.sum_const,smul_eq_mul,mul_one] using bound

theorem linearProduct_eval_zero (p:ℕ) [CharP F p] (s:Finset ℕ)
    (bound:∀b∈s,b<p) (a:ℕ) (small:a<p):
    (linearProduct s:F[X]).eval (-(a:F))=0 ↔ a∈s:=by
  classical
  simp only [linearProduct,eval_prod,linear,eval_add,eval_X,eval_C]
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨b,mem,zero⟩
    have same:(b:F)=(a:F):=sub_eq_zero.mp (by simpa only [sub_eq_add_neg,add_comm] using zero)
    have eq_:b=a:=CharP.natCast_injOn_Iio F p (bound b mem) small same
    exact eq_ ▸ mem
  · intro mem
    exact ⟨a,mem,neg_add_cancel _⟩

theorem linearProduct_injective (p:ℕ) [CharP F p] (s t:Finset ℕ)
    (smallS:∀a∈s,a<p) (smallT:∀a∈t,a<p)
    (same:(linearProduct s:F[X])=linearProduct t):s=t:=by
  ext a
  by_cases small:a<p
  · rw [←linearProduct_eval_zero (F:=F) p s smallS a small,
      ←linearProduct_eval_zero (F:=F) p t smallT a small,same]
  · exact iff_of_false (fun h=>small (smallS a h)) (fun h=>small (smallT a h))

theorem root_determines {r:ℕ} {ζ:F} (primitive:IsPrimitiveRoot ζ r)
    (G:Finset ℕ) (range_:∀u∈G,u<r) (f g:F[X])
    (df:f.natDegree<G.card) (dg:g.natDegree<G.card)
    (witnesses:∀u∈G,∃m,m%r=u ∧ Introspective r m f ∧ Introspective r m g)
    (same:f.eval ζ=g.eval ζ):f=g:=by
  classical
  by_contra different
  have nonzero:f-g≠0:=sub_ne_zero.mpr different
  let roots:=G.image (fun u=>ζ^u)
  have inject:Set.InjOn (fun u=>ζ^u) (G:Set ℕ):=by
    intro u hu v hv eq_
    exact primitive.pow_inj (range_ u hu) (range_ v hv) eq_
  have count:roots.card=G.card:=Finset.card_image_of_injOn inject
  have contained:roots.val⊆(f-g).roots:=by
    intro x hx
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨m,residue,hf,hg⟩:=witnesses u hu
    have eq_:f.eval (ζ^u)=g.eval (ζ^u):=by
      have a:=hf ζ primitive.pow_eq_one
      have b:=hg ζ primitive.pow_eq_one
      rw [eval_power_mod primitive.pow_eq_one m,residue] at a b
      exact a.symm.trans ((congrArg (fun z:F=>z^m) same).trans b)
    apply (Polynomial.mem_roots nonzero).mpr
    change (f-g).eval (ζ^u)=0
    rw [eval_sub,eq_,sub_self]
  have cardinal:=Polynomial.card_le_degree_of_subset_roots contained
  rw [count] at cardinal
  have degree:=(Polynomial.natDegree_sub_le f g)
  exact (lt_of_le_of_lt (cardinal.trans degree) (max_lt df dg)).false

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.linearProduct_injective
#print axioms Paper7.NativeAKS.root_determines
