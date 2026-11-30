import Paper7.NativeAKSLinearProducts
import Paper7.NativeAKSResidues

namespace Paper7.NativeAKS
open Polynomial
open scoped BigOperators

variable {F:Type*} [Field F]
noncomputable def productValues (ζ:F) (s:ℕ):Finset F:=by
  classical
  exact (Finset.range s).powerset.image (fun A=>(linearProduct A:F[X]).eval ζ)

theorem productValues_card (r n p:ℕ) (prime:r.Prime) [Fact p.Prime] [CharP F p]
    (rn:¬r∣n) (rp:¬r∣p) (pbig:r<p) (ζ:F) (primitive:IsPrimitiveRoot ζ r)
    (tested:∀a<r,Introspective r n (linear a:F[X])):
    (productValues ζ ((residueSet r n p).card-1)).card=2^((residueSet r n p).card-1):=by
  classical
  let G:=residueSet r n p
  have gbound:G.card≤r:=residueSet_card r n p prime
  have gpos:0<G.card:=Finset.card_pos.mpr ⟨_,residue_represented r n p prime rn rp 0 0⟩
  have degree (A:Finset ℕ) (mem:A∈(Finset.range (G.card-1)).powerset):
      (linearProduct A:F[X]).natDegree<G.card:=by
    have card:A.card≤G.card-1:=by
      have h:=Finset.card_le_card (Finset.mem_powerset.mp mem)
      simpa only [Finset.card_range] using h
    exact (linearProduct_degree A).trans_lt (by omega)
  have small (A:Finset ℕ) (mem:A∈(Finset.range (G.card-1)).powerset):∀a∈A,a<r:=by
    intro a ha
    have h:=Finset.mem_range.mp ((Finset.mem_powerset.mp mem) ha)
    omega
  have introN (A:Finset ℕ) (mem:A∈(Finset.range (G.card-1)).powerset):
      Introspective r n (linearProduct A:F[X]):=
    linearProduct_introspective A (fun a ha=>tested a (small A mem a ha))
  have introP (A:Finset ℕ):Introspective r p (linearProduct A:F[X]):=
    linearProduct_introspective A (fun a _=>prime_introspective p r a)
  have inject:Set.InjOn (fun A=>(linearProduct A:F[X]).eval ζ)
      ((Finset.range (G.card-1)).powerset:Set (Finset ℕ)):=by
    intro A ha B hb same
    have polynomials:(linearProduct A:F[X])=linearProduct B:=by
      apply root_determines primitive G (residueSet_range r n p prime) _ _ (degree A ha) (degree B hb) _ same
      intro u hu
      obtain ⟨ij,_,rfl⟩:=Finset.mem_image.mp hu
      refine ⟨n^ij.1*p^ij.2,rfl,?_,?_⟩
      · exact introspective_mul_index (introspective_pow_index (introN A ha) _) (introspective_pow_index (introP A) _)
      · exact introspective_mul_index (introspective_pow_index (introN B hb) _) (introspective_pow_index (introP B) _)
    exact linearProduct_injective p A B
      (fun a h=>(small A ha a h).trans pbig) (fun a h=>(small B hb a h).trans pbig) polynomials
  change ((Finset.range (G.card-1)).powerset.image (fun A=>(linearProduct A:F[X]).eval ζ)).card=_
  rw [Finset.card_image_of_injOn inject,Finset.card_powerset,Finset.card_range]

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.productValues_card
