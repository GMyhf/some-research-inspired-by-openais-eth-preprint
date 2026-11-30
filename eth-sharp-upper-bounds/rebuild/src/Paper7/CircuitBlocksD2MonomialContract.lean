import Paper7.NativePrimeMonomialFile
import Paper7.CircuitBlocksLocalScalarWords

namespace Paper7.CircuitBlocks.Boundary.Monomial
open NativeIntegerMonomial MainReconstruction NativeFinite Polynomial
  PermissionCompanionPolynomial PermissionJetRingRegisters FinitePrecision
open scoped Polynomial BigOperators

noncomputable def localPolynomial (R:Type*) [CommSemiring R] (q:ℕ) (z:ℤ):R[X]:=
  if 0<residue q z then X^exponent q z else 0

noncomputable def localJet (f:TruncatedProbeMenu.Base[X]) (p ell q:ℕ) (z:ℤ):AlgebraWord f p ell:=
  takeJet ell (localPolynomial (NativeWords.Word (AdjoinRoot f) p) q z)

theorem coeff_local (R:Type*) [CommSemiring R] (q:ℕ) (z:ℤ) (r:ℕ):
    (localPolynomial R q z).coeff r=if 0<residue q z ∧ r=exponent q z then 1 else 0:=by
  by_cases active:0<residue q z <;>simp [localPolynomial,active,coeff_X_pow]

theorem local_coordinate (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (p ell q:ℕ) (z:ℤ) (r:Fin ell) (i:Fin (n+1)):
    coord (basis f hm degree) p (readJet ell r (localJet f p ell q z)) i=
      if 0<residue q z ∧ r.val=exponent q z ∧ i.val=0 then 1 else 0:=by
  rw [localJet,read_take,coeff_local]
  have nil:coord (basis f hm degree) p 0 i=0:=map_zero (PermissionCoordinateAlgebra.coordinate (basis f hm degree) p i)
  by_cases pos:0<residue q z <;>by_cases coeff:r.val=exponent q z <;>simp [pos,coeff,PermissionJetRingOne.one_coord,nil]

theorem single_product (R:Type*) [CommSemiring R] (q:ℕ) (prime:q.Prime) (z:Fin v→ℤ):
    (∏i,localPolynomial R q (z i))=(code q prime z).elim 0 (fun i=>X^i.val):=by
  classical
  by_cases active:∀i,0<residue q (z i)
  · simp only [code,dif_pos active,Option.elim_some]
    rw [←Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl (fun i _=>if_pos (active i))
  · obtain ⟨i,off⟩:=not_forall.mp active
    rw [code,dif_neg active,Option.elim_none,Finset.prod_eq_zero (Finset.mem_univ i) (show localPolynomial R q (z i)=0 from if_neg off)]

theorem whole_coeff (R:Type*) [CommRing R] (q:ℕ) (prime:q.Prime) (weights:Fin v→(Fin M→Bool)→ℤ)
    (j:Fin (1+v*(q-2))):
    (∑x,∏i,localPolynomial R q (weights i x)).coeff j.val=(coefficients q prime weights j:R):=by
  classical
  rw [finset_sum_coeff]
  simp only [coefficients,NativeComplexity.IntegerWeightCode.histogram,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply Finset.sum_congr rfl;intro x _
  rw [single_product _ q prime]
  cases val:code q prime (fun i=>weights i x) with
  | none=>simp
  | some d=>
    simp only [Option.elim_some,coeff_X_pow,Option.some.injEq]
    by_cases eq:j=d
    · subst d;simp
    · have ne:j.val≠d.val:=fun h=>eq (Fin.ext h)
      simp [ne,Ne.symm eq]

theorem root_coefficient (f:TruncatedProbeMenu.Base[X]) (p q:ℕ) (prime:q.Prime) (weights:Fin v→(Fin M→Bool)→ℤ)
    (j:Fin (1+v*(q-2))):
    readJet _ j (∑x,∏i,localJet f p (1+v*(q-2)) q (weights i x))=
      (coefficients q prime weights j:NativeWords.Word (AdjoinRoot f) p):=by
  classical
  let l:=1+v*(q-2)
  let W:=NativeWords.Word (AdjoinRoot f) p
  have lift:(∑x,∏i,localJet f p l q (weights i x))=takeJet l (∑x,∏i,localPolynomial W q (weights i x)):=by
    simp only [map_sum,map_prod,localJet];rfl
  rw [lift,read_take,whole_coeff W q prime weights j]

end Paper7.CircuitBlocks.Boundary.Monomial
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.local_coordinate
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.root_coefficient

