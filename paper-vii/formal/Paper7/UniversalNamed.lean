import Paper7.InjectionPins
import Paper7.TruthToNand

namespace Paper7.UniversalNamed

open SharedCircuit TruthComposition UniversalExecution
open scoped Classical

variable {I : Type} [Fintype I]

def size (c : TruthComposition.Circuit I) : ℕ :=
  (TruthToNand.ofTruth c).length+Fintype.card I+1

noncomputable def embed (c : TruthComposition.Circuit I) (i : I) : Fin (size c) :=
  ⟨(Fintype.equivFin I i).val,by have h := (Fintype.equivFin I i).isLt; dsimp [size]; omega⟩

theorem embed_injective (c : TruthComposition.Circuit I) : Function.Injective (embed c) := by
  intro i j h
  apply (Fintype.equivFin I).injective
  apply Fin.ext
  exact congrArg (fun z : Fin (size c) => z.val) h

noncomputable def program (c : TruthComposition.Circuit I) : Program (BoolGate (Fin (size c))) (size c) :=
  UniversalPadding.pad (UniversalPadding.inputMap (embed c) (TruthToNand.ofTruth c).body) (Fintype.card I+1)

def output (c : TruthComposition.Circuit I) : Fin (size c) :=
  UniversalPadding.shifted (TruthToNand.ofTruth c).output (Fintype.card I+1)

noncomputable def description (c : TruthComposition.Circuit I) :
    ℕ → Fin (UniversalCodec.width (size c)) → Bool :=
  UniversalOutput.description (program c) (output c)

noncomputable def descriptor (c : TruthComposition.Circuit I) :
    Fin (size c+1)×Fin (UniversalCodec.width (size c)) → Bool :=
  fun p => description c p.1.val p.2

theorem run (c : TruthComposition.Circuit I) (x : I → Bool) :
    (program c).run (BoolGate.interpret (InjectionPins.extend (embed c) x)) (output c)=c.eval x := by
  rw [program,output,UniversalPadding.pad_value,UniversalPadding.inputMap_value]
  have hx : InjectionPins.extend (embed c) x ∘ embed c=x := by
    funext i
    exact InjectionPins.extend_at (embed c) (embed_injective c) x i
  rw [hx]
  exact TruthToNand.circuit_correct c x

theorem universal (c : TruthComposition.Circuit I) (x : I → Bool) :
    (UniversalOutput.verifier (size c)).eval (Sum.elim (descriptor c) (InjectionPins.extend (embed c) x))=c.eval x := by
  have hh := UniversalOutput.correct (program c) (output c) (InjectionPins.extend (embed c) x)
  exact hh.trans (run c x)

theorem size_bound (c : TruthComposition.Circuit I) : size c≤49*c.length+Fintype.card I+1 := by
  have hh := TruthToNand.circuit_cost c
  dsimp [size]
  omega

#print axioms universal
#print axioms size_bound

end Paper7.UniversalNamed
