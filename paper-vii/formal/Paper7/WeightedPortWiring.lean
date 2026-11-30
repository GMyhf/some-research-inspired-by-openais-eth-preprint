import Paper7.WeightedInjection
import Paper7.HomogeneousCompilation

namespace Paper7.WeightedPortWiring

open TreeDescent HomogeneousCompilation
open scoped Classical

variable {R S T V E J : Type} [CommRing R] [CommRing S]

noncomputable def wire (mark : T → V) (put : T → J) (v : V) (b : Bool) : Wire R (E⊕J) :=
  if h : ∃ t,mark t=v then if b then .inl (.inr (put h.choose)) else .inr 1 else .inr 1

noncomputable def circuit (mark : T → V) (put : T → J) : Circuit R (E⊕J) ((V×Bool)⊕E) :=
  .wiring (fun a => a.elim (fun z => wire mark put z.1 z.2) (fun e => .inl (.inl e)))

theorem cost (mark : T → V) (put : T → J) : (circuit (R:=R) (E:=E) mark put).gates=0 := rfl

theorem value [Fintype T] [Fintype V] (f : R →+* S) (mark : T → V) (put : T → J) (x : E⊕J → S) :
    (circuit mark put).evalMap f x=Sum.elim
      (fun z : V×Bool => WeightedInjection.weights mark (fun t => x (.inr (put t))) z.1 z.2)
      (fun e => x (.inl e)) := by
  funext a
  cases a with
  | inr e => rfl
  | inl z =>
    simp only [circuit,Circuit.evalMap,Wire.evalMap,Sum.elim_inl,wire,WeightedInjection.weights]
    split_ifs <;> simp

#print axioms cost
#print axioms value

end Paper7.WeightedPortWiring
