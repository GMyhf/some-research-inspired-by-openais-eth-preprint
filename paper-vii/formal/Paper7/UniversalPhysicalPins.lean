import Paper7.UniversalProjection
import Paper7.FinitePrecisionUniversalPrice

/-! The M4 projection on explicit, consecutively numbered source inputs.
No choice of a finite-type enumeration is used by the constructor. -/
namespace Paper7.UniversalPhysical
open SharedCircuit MvPolynomial UniversalCodec UniversalExecution

structure Source where
  inputs : ℕ
  gates : ℕ
  body : Program (BoolGate (Fin inputs)) gates
  output : Fin gates

namespace Source
def size (p : Source) : ℕ := p.gates+p.inputs+1
def embed (p : Source) (i : Fin p.inputs) : Fin p.size := ⟨i.val,by have := i.isLt; unfold size; omega⟩
def padded (p : Source) : Program (BoolGate (Fin p.size)) p.size := UniversalPadding.padded p.body
def output' (p : Source) : Fin p.size := UniversalPadding.paddedOutput p.output
def descriptor (p : Source) (j : Fin (p.size+1) × Fin (width p.size)) : Bool :=
  UniversalOutput.description p.padded p.output' j.1.val j.2
def value (p : Source) (x : Fin p.inputs → Bool) : Bool := p.body.run (BoolGate.interpret x) p.output

theorem embed_injective (p : Source) : Function.Injective p.embed := by
  intro i j h; exact Fin.ext (congrArg (fun z:Fin p.size=>z.val) h)

theorem exists_embed (p : Source) (j : Fin p.size) : (∃i,p.embed i=j) ↔ j.val<p.inputs := by
  constructor
  · rintro ⟨i,rfl⟩; exact i.isLt
  · intro h; exact ⟨⟨j.val,h⟩,rfl⟩

theorem extend_data (p : Source) (x : Fin p.inputs → Bool) :
    InjectionPins.extend p.embed x=UniversalPadding.data (n:=p.gates) x := by
  funext j
  by_cases h:j.val<p.inputs
  · have e:p.embed ⟨j.val,h⟩=j:=rfl
    rw [←e,InjectionPins.extend_at p.embed p.embed_injective]
    simp [UniversalPadding.data,embed,h]
  · simp [InjectionPins.extend,exists_embed,h,UniversalPadding.data]

theorem universal (p : Source) (x : Fin p.inputs → Bool) :
    (UniversalOutput.verifier p.size).eval
      (Sum.elim p.descriptor (InjectionPins.extend p.embed x))=p.value x := by
  rw [extend_data]
  exact UniversalPadding.universal p.body p.output x

/-- A concrete hard pin is either a retained named variable or one Boolean
constant. Its printed form never requires arithmetic on a field constant. -/
def pin (p : Source) (z : Input p.size × Bool) : (Fin p.inputs × Bool) ⊕ Bool :=
  match z.1 with
  | .inl j => .inr (z.2==p.descriptor j)
  | .inr j => if h:j.val<p.inputs then .inl (⟨j.val,h⟩,z.2) else .inr (!z.2)

def wire {K : Type} [Zero K] [One K] (p : Source) (z : Input p.size × Bool) :
    TreeDescent.Wire K (Fin p.inputs × Bool) :=
  (p.pin z).map id (fun b=>if b then 1 else 0)

theorem wire_value {K : Type} [CommRing K] (p : Source) (j : Input p.size) (b : Bool) :
    TreeDescent.Wire.evalMap C X (p.wire (K:=K) (j,b))=
      VerifierSoft.pinned p.descriptor
        (InjectionPins.weights p.embed (fun i b=>(X (i,b):MvPolynomial (Fin p.inputs × Bool) K))) j b := by
  cases j with
  | inl j => by_cases h:b=p.descriptor j <;> simp [wire,pin,TreeDescent.Wire.evalMap,VerifierSoft.pinned,h]
  | inr j =>
    by_cases h:j.val<p.inputs
    · have e:p.embed ⟨j.val,h⟩=j:=rfl
      have v:=InjectionPins.weight_at p.embed p.embed_injective
        (fun i b=>(X (i,b):MvPolynomial (Fin p.inputs × Bool) K)) ⟨j.val,h⟩ b
      rw [e] at v
      simpa [wire,pin,TreeDescent.Wire.evalMap,VerifierSoft.pinned,h] using v.symm
    · cases b <;> simp [wire,pin,TreeDescent.Wire.evalMap,VerifierSoft.pinned,
        InjectionPins.weights,exists_embed,h]

theorem projection {K : Type} [Field K] (p : Source) :
    ArithmeticProjection.project (p.wire (K:=K)) ((VerifierFamilies.E K).polynomial p.size)=
      VerifierSoft.polynomial (R:=K) p.value := by
  change eval₂ C (fun z=>TreeDescent.Wire.evalMap C X (p.wire z))
    (VerifierSoft.polynomial (R:=K) (UniversalOutput.verifier p.size).eval)=_
  have hw:(fun z=>TreeDescent.Wire.evalMap C X (p.wire (K:=K) z))=
      (fun z=>VerifierSoft.pinned p.descriptor
        (InjectionPins.weights p.embed (fun i b=>(X (i,b):MvPolynomial (Fin p.inputs × Bool) K))) z.1 z.2):=by
    funext z;exact p.wire_value z.1 z.2
  rw [hw,VerifierSoft.apply_polynomial,VerifierSoft.pin_count,
    InjectionPins.count p.embed p.embed_injective]
  apply congrArg (fun f=>VerifierSoft.count f (fun i b=>(X (i,b):MvPolynomial (Fin p.inputs × Bool) K)))
  funext x;exact p.universal x
end Source
end Paper7.UniversalPhysical
#print axioms Paper7.UniversalPhysical.Source.projection
