import Paper7.QuantumDoubledWords

/-! The integer-polynomial D6a kernel is fed the complete ket/bra
geometry with its equality and quiet-line tables. Reduction modulo the
original monic relation yields the marginal numerator in its own basis. -/
noncomputable section
namespace Paper7.QuantumDoubledPolynomial
open Polynomial QuantumCyclotomic QuantumFrontier QuantumCircuit QuantumNetwork QuantumTerminal QuantumMarginal QuantumDoubled QuantumPolynomial
open scoped Polynomial Classical BigOperators
abbrev V (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):=Vertex gs x z J⊕Segment gs x z
def localWord (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s:Edge gs J→Bool):V gs x z J→Word:=
  Sum.elim (fun u=>leftWord gs x z J u s) (fun u=>rightWord gs x z J u s)
def entries (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (j:Fin (Fintype.card (V gs x z J)))
    (s:Fin (Fintype.card (Edge gs J))→Bool):Fin 4→ℤ:=
  coords (localWord gs x z J (s∘(Fintype.equivFin _)) ((Fintype.equivFin _).symm j))
def poly (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):ℤ[X]:=NativeIntegerPolynomial.contraction (entries gs x z J)
theorem evaluated (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):
    aeval (value omega) (poly gs x z J)=value (projected gs x z J):=by
  let E:=Fintype.equivFin (Edge gs J);let Q:=Fintype.equivFin (V gs x z J)
  let σ:=Equiv.arrowCongr E (Equiv.refl Bool)
  rw [←actual_edges gs x z J,poly,NativeIntegerPolynomial.contraction,map_sum,←σ.sum_comp]
  apply Finset.sum_congr (by ext;simp);intro s _
  rw [←QuantumDoubled.at_ gs x z J s]
  rw [map_prod,←Q.prod_comp]
  have recover (e:Edge gs J):(σ s) (E e)=s e:=by simp [σ,Equiv.arrowCongr,E]
  have lifted (u:V gs x z J):aeval (value omega) (NativeIntegerPolynomial.entry (entries gs x z J (Q u) (σ s)))=
      value (localWord gs x z J s u):=by
    unfold entries;rw [as_value];apply congrArg value
    have comp:(σ s)∘(Fintype.equivFin _)=s:=funext recover
    rw [comp];exact congrArg (localWord gs x z J s) (Q.symm_apply_apply u)
  simp_rw [lifted];rw [Fintype.prod_sum_type];simp only [localWord,Sum.elim_inl,Sum.elim_inr,leftWord_value,rightWord_value]
theorem coordinates (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (N:ℕ) (high:(poly gs x z J).natDegree<N):
    NativeMonicHorner.reduce monic ((List.range N).map (poly gs x z J).coeff)=coords (projected gs x z J):=by
  let v:=NativeMonicHorner.reduce monic ((List.range N).map (poly gs x z J).coeff)
  have h:=NativeMonicHorner.reduced_value monic (value omega) root ((List.range N).map (poly gs x z J).coeff)
  rw [NativeMonicHorner.formal_coefficients _ _ high,evaluated] at h
  have eq:value (unpack v)=value (projected gs x z J):=by rw [←as_value,unpacked];exact h
  exact (unpacked v).symm.trans (congrArg coords (value_injective eq))
#print axioms coordinates
end Paper7.QuantumDoubledPolynomial
end
