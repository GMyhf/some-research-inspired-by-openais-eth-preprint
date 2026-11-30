import Paper7.QuantumDoubledHeight
import Paper7.QuantumAmplitudePostFile

/-! Feed the original D6a signed radix decoder and monic Horner
machine the integer contraction of the actual doubled graph. The four
ordinary output words are exactly (A,B,0,-B) of the selected marginal. -/
noncomputable section
namespace Paper7.QuantumDoubledPolynomial
open Polynomial QuantumCyclotomic QuantumFrontier QuantumCircuit QuantumNetwork QuantumMarginal NativeIntegerPolynomial
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial
def edgeCount (gs:List (Gate n)) (J:Finset (Fin n)):=Fintype.card (Edge gs J)
def nodeCount (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):=Fintype.card (V gs x z J)
def radix (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):=
  digitBound (edgeCount gs J) (nodeCount gs x z J) 4 (fun _=>localHeight gs)
def degreeLength (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):=nodeCount gs x z J*3+1
def width (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):=NativeMonicHorner.precision (radix gs x z J) 0 (degreeLength gs x z J)
def source (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):=
  let b:=radix gs x z J;let k:=degreeLength gs x z J
  NativePolynomialPost.source b (width gs x z J) k 3 (k*(b+1)) QuantumPolynomial.monic ((poly gs x z J).eval ((2:ℤ)^(b+1)))
theorem original_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun L=>C*(L+1)^e) ∧
    ∀(n:ℕ) (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)),
      let p:=two gs x z J
      Fields.bits (f (source gs x z J))=NativeMonicHorner.coefficients (width gs x z J) 3 ![p.a,p.b,0,-p.b] ∧
        marginal gs x z J=QuantumSurd.value p/2^(denom gs):=by
  obtain ⟨D,o,f,C,e,cost,all_⟩:=formal_postprocessor
  refine ⟨D,o,f,C,e,cost,?_⟩;intro n gs x z J
  obtain ⟨ec,ed,value_⟩:=QuantumMarginal.original gs x z J
  have v:=all_ (edgeCount gs J) (nodeCount gs x z J) 3 0 (entries gs x z J) (fun _=>localHeight gs) (X^4+1) (entries_small gs x z J)
  dsimp only at v;rw [QuantumPolynomial.coefficients_] at v
  have high:(poly gs x z J).natDegree<degreeLength gs x z J:=Nat.lt_succ_of_le (degree_bound (entries gs x z J))
  change Fields.bits (f (source gs x z J))=NativeMonicHorner.resultFile (width gs x z J) 3 (degreeLength gs x z J) QuantumPolynomial.monic (poly gs x z J).coeff at v
  rw [v,NativeMonicHorner.resultFile,coordinates gs x z J _ high]
  refine ⟨congrArg (NativeMonicHorner.coefficients _ 3) ?_,value_⟩
  funext j;fin_cases j <;>first | rfl | exact ec | exact ed
#print axioms original_file
end Paper7.QuantumDoubledPolynomial
end
