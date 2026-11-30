import Paper7.AlgebraPermissionContamination
import Paper7.AlgebraPermissionBalancedGates

/-! Group the replacement contexts obtained from the evaluated circuit
by the actual gate polynomial. Homogeneity of the final output forces
one common gate degree, even without a gate-homogeneity hypothesis. -/
namespace Paper7.PermissionGateContexts
open Finset MvPolynomial CopyCuts PermissionCycleMonomials PermissionSignedParts PermissionPositiveSupport
open PermissionBalancedGates PermissionContamination
open scoped Classical BigOperators
noncomputable section
variable {N:ℕ}(big:2≤N){K:Type}[Field K]
abbrev Poly (N:ℕ)(K:Type)[Field K]:=MvPolynomial (Edge N) K
def band (N:ℕ):Finset ℕ:=(range (N+1)).filter (fun q=>N≤3*q ∧ 3*q≤2*N)
def factor (N q:ℕ):ℕ:=(q-1).factorial*(N-q-1).factorial
def cap (N:ℕ):ℕ:=(band N).sup (factor N)
def middle (N:ℕ):ℕ:=((N+1)/2-1).factorial
def contaminated (O:Poly N K):ℕ:=(O.support\family big).card

def use (T G:Poly N K)(m:PermissionCycleMonomials.Mon N):Prop:=
  ∃u∈G.support,∃v,u+v=m ∧ N≤3*u.degree ∧ 3*u.degree≤2*N ∧ frame T G v
def slice (T G:Poly N K):Finset (PermissionCycleMonomials.Mon N):=(family big).filter (use T G)
def around (T G:Poly N K):Finset (PermissionCycleMonomials.Mon N):=
  (((family big)×ˢG.support).image (fun z=>z.1-z.2)).filter (frame T G)

theorem in_around {T G:Poly N K}{m u v:PermissionCycleMonomials.Mon N}(good:m∈family big)(have_:u∈G.support)
    (eq:u+v=m)(fits:frame T G v):v∈around big T G:=by
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(m,u),mem_product.mpr ⟨good,have_⟩,?_⟩,fits⟩
  change m-u=v
  rw [←eq,add_tsub_cancel_left]

theorem unit_price (T G:Poly N K)(hom:T.IsHomogeneous N):
    middle N*(slice big T G).card≤(middle N+contaminated big T)*cap N:=by
  by_cases non:(slice big T G).Nonempty
  · obtain ⟨m,hm⟩:=non
    obtain ⟨goodM,u,ug,v,eq,lo,hi,fr⟩:=mem_filter.mp hm
    let q:=u.degree;let A:=G.support;let B:=around big T G
    have fr0:v∈B:=in_around big goodM ug eq fr
    have output {a:PermissionCycleMonomials.Mon N}(h:a∈T.support):a.degree=N:=
      by_contra fun bad=>mem_support_iff.mp h (hom.coeff_eq_zero bad)
    have sumq:q+v.degree=N:=by simpa only [q,Finsupp.degree_add] using output (fr u ug)
    have inside (a)(ha:a∈A)(b)(hb:b∈B):a+b∈T.support:=(mem_filter.mp hb).2 a ha
    have ad (a)(ha:a∈A):a.degree=q:=by
      have deg:=output (inside a ha v fr0)
      rw [Finsupp.degree_add] at deg;omega
    have bd (b)(hb:b∈B):b.degree=N-q:=by
      have deg:=output (inside u ug b hb)
      rw [Finsupp.degree_add] at deg;omega
    have sub:slice big T G⊆PermissionContamination.good big A B:=by
      intro w hw;obtain ⟨gw,t,tg,c,eq,_,_,fit⟩:=mem_filter.mp hw
      exact mem_filter.mpr ⟨gw,t,tg,c,in_around big gw tg eq fit,eq⟩
    have printq:q∈band N:=mem_filter.mpr ⟨mem_range.mpr (by dsimp [q];omega),lo,hi⟩
    have mx:factor N q≤cap N:=le_sup printq
    have bounds:=rectangle big T.support A B (q:=q) (by dsimp [q];omega) (by dsimp [q];omega)
      ⟨u,ug⟩ ⟨v,fr0⟩ ad bd inside
    exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans
      (bounds.trans (Nat.mul_le_mul_left _ mx))
  · simp [not_nonempty_iff_eq_empty.mp non]

#print axioms in_around
#print axioms unit_price
end
end Paper7.PermissionGateContexts
