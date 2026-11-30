import Paper7.SynthesisCanonicalCycle
import Paper7.PolynomialCircuit

/-! The same S5 quadratic extraction factor on the nonuniform shared-circuit
model itself, including arbitrary wiring, reuse, and free constants. -/
noncomputable section
namespace Paper7.Synthesis.CanonicalCycle
open TreeDescent MvPolynomial PermanentEncoding
open scoped Classical BigOperators
variable {K I:Type} [Field K]

def scaledWire (d:ℕ) (z:I×Fin (d+1)):Wire K I:=if z.2.val=1 then .inl z.1 else .inr 0

def layer (d:ℕ) (c:Circuit K I Unit):Circuit K I Unit:=
  .seq (.wiring (scaledWire d)) (.seq (PolynomialCircuit.compile d c) (.wiring fun _=>.inl ((),⟨d,by omega⟩)))

theorem layer_cost (d:ℕ) (c:Circuit K I Unit):(layer d c).gates≤2*(d+1)^2*c.gates:=by
  simp only [layer,Circuit.gates,zero_add,add_zero];exact PolynomialCircuit.cost d c

theorem layer_correct (d:ℕ) (c:Circuit K I Unit):
    (layer d c).evalMap C X ()=homogeneousComponent d (c.evalMap C X ()):=by
  let g:I→Polynomial (MvPolynomial I K):=fun i=>Polynomial.C (X i)*Polynomial.X
  have input_ (z:I×Fin (d+1)):Wire.evalMap C X (scaledWire d z)=(g z.1).coeff z.2.val:=by
    by_cases k:z.2.val=1 <;>simp [scaledWire,Wire.evalMap,g,Polynomial.coeff_X,k,eq_comm]
  have start:(fun z:I×Fin (d+1)=>Wire.evalMap C X (scaledWire d z))=fun z=>(g z.1).coeff z.2.val:=funext input_
  change (PolynomialCircuit.compile d c).evalMap C (fun z=>Wire.evalMap C X (scaledWire d z)) ((),⟨d,by omega⟩)=_
  rw [start,PolynomialCircuit.correct C d c g,←DegreeComponent.scale_coefficient]
  have stepa:(DegreeComponent.scale (I:=I) (R:=K)).comp C=Polynomial.C.comp C:=by ext a;simp [DegreeComponent.scale]
  have stepb:(DegreeComponent.scale (I:=I) (R:=K))∘X=g:=by funext a;simp [DegreeComponent.scale,g]
  rw [BooleanSelectors.map_eval,stepa,stepb]

theorem shared {N:ℕ} (G:Fin N→Fin N→Bool) (root:Fin N) (c:Circuit K (Edge G) Unit)
    (multi:∀e,(c.evalMap C X ()).degreeOf e≤1)
    (correct:∀x:Edge G→Bool,eval (fun e=>if x e then (1:K) else 0) (c.evalMap C X ())=(count G root x:K)):
    ∃p:Circuit K (Fin N×Fin N) Unit,p.gates≤2*(N+1)^2*c.gates ∧
       p.evalMap C X ()=HamiltonianPolynomial.polynomial G X:=by
  let s:=layer N c
  refine ⟨ArithmeticProjection.circuit (embed G) s,(ArithmeticProjection.cost ..).le.trans (layer_cost ..),?_⟩
  rw [ArithmeticProjection.correct,show s=layer N c from rfl,layer_correct,canonical G root _ multi correct,
    HamiltonianSoft.soft_component,graph_hard]

end Paper7.Synthesis.CanonicalCycle
#print axioms Paper7.Synthesis.CanonicalCycle.layer_correct
#print axioms Paper7.Synthesis.CanonicalCycle.shared
