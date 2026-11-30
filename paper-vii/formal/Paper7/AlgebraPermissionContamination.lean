import Paper7.AlgebraPermissionMonomialCompletion

/-! For a genuine independent support rectangle A+B, count good
Hamiltonian products in both directions and charge distinct forbidden
products to the positive output support. -/
namespace Paper7.PermissionContamination
open Finset PermissionCycleMonomials PermissionMonomialCompletion
open scoped Classical
noncomputable section
variable {N:ℕ}(big:2≤N)
def good (A B:Finset (Mon N)):Finset (Mon N):=
  (family big).filter (fun m=>∃a∈A,∃b∈B,a+b=m)
theorem exchange (A B:Finset (Mon N)):good big A B=good big B A:=by
  ext m;simp only [good,mem_filter];constructor
  · rintro ⟨g,a,va,b,vb,eq⟩;exact ⟨g,b,vb,a,va,(add_comm b a).trans eq⟩
  · rintro ⟨g,b,vb,a,va,eq⟩;exact ⟨g,a,va,b,vb,(add_comm a b).trans eq⟩

theorem good_count (A B:Finset (Mon N)){q:ℕ}(small:q<N)(degrees:∀a∈A,a.degree=q):
    (good big A B).card≤A.card*(N-q-1).factorial:=by
  have sub:good big A B⊆A.biUnion (completions big):=by
    intro m h
    obtain ⟨hm,a,va,b,_,rfl⟩:=mem_filter.mp h
    exact mem_biUnion.mpr ⟨a,va,mem_filter.mpr ⟨hm,le_add_right le_rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul A (completions big) _ (fun a ha=>by
    have eq:=degrees a ha
    simpa only [eq] using bound big a (eq ▸ small)))

theorem opposite (O A B:Finset (Mon N))(a:Mon N)(ha:a∈A)(small:a.degree<N)
    (inside:∀x∈A,∀y∈B,x+y∈O):
    B.card≤(N-a.degree-1).factorial+(O\family big).card:=by
  have sub:B.image (a+·)⊆completions big a ∪ (O\family big):=by
    intro m hm;obtain ⟨b,vb,rfl⟩:=mem_image.mp hm
    by_cases yes:a+b∈family big
    · exact mem_union_left _ (mem_filter.mpr ⟨yes,le_add_right le_rfl⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨inside a ha b vb,yes⟩)
  have c:=card_le_card sub
  rw [card_image_of_injective _ (add_right_injective a)] at c
  exact c.trans ((card_union_le _ _).trans (Nat.add_le_add_right (bound big a small) _))

theorem rectangle (O A B:Finset (Mon N)){q:ℕ}(qpos:0<q)(qsmall:q<N)(an:A.Nonempty)(bn:B.Nonempty)
    (ad:∀a∈A,a.degree=q)(bd:∀b∈B,b.degree=N-q)(inside:∀x∈A,∀y∈B,x+y∈O):
    let a:=(q-1).factorial
    let b:=(N-q-1).factorial
    let C:=(O\family big).card
    let E:=((N+1)/2-1).factorial
    E*(good big A B).card≤(E+C)*(a*b):=by
  dsimp only
  let a:=(q-1).factorial;let b:=(N-q-1).factorial
  let C:=(O\family big).card;let E:=((N+1)/2-1).factorial
  change E*(good big A B).card≤(E+C)*(a*b)
  obtain ⟨aa,ha⟩:=an;obtain ⟨bb,hb⟩:=bn
  have x:=good_count big A B qsmall ad
  have y:=good_count big B A (by omega:N-q<N) bd
  rw [←exchange big A B,show N-(N-q)-1=q-1 by omega] at y
  have bz:=opposite big O A B aa ha (by rw [ad _ ha];omega) inside
  rw [ad _ ha] at bz
  have az:=opposite big O B A bb hb (by rw [bd _ hb];omega) (fun b h a g=>by rw [add_comm];exact inside a g b h)
  rw [bd _ hb,show N-(N-q)-1=q-1 by omega] at az
  change B.card≤b+C at bz;change A.card≤a+C at az
  by_cases first:q≤N-q
  · have eb:E≤b:=Nat.factorial_le (by omega)
    have count: (good big A B).card≤(b+C)*a:=y.trans (Nat.mul_le_mul_right a bz)
    have scaled:=Nat.mul_le_mul_left E count
    have scaledC:=Nat.mul_le_mul_left (C*a) eb
    nlinarith only [scaled,scaledC]
  · have ea:E≤a:=Nat.factorial_le (by omega)
    have count: (good big A B).card≤(a+C)*b:=x.trans (Nat.mul_le_mul_right b az)
    have scaled:=Nat.mul_le_mul_left E count
    have scaledC:=Nat.mul_le_mul_left (C*b) ea
    nlinarith only [scaled,scaledC]

#print axioms good_count
#print axioms opposite
#print axioms rectangle
end
end Paper7.PermissionContamination
