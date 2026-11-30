import Paper7.GenericNativePaid

/-! U3's normal-form consequence is precomposition of actual polynomial
file programs. The objects, their semantics, validity domain and the
requested guarantee are fixed throughout; no equivalence oracle or
normal-form representative is manufactured by this theorem. -/
noncomputable section
namespace Paper7.GenericNative.NormalForms
open NativeDfsControl NativeDfsControl.Files
attribute [local irreducible] Prints Computes

structure Presentation (X Y : Type) where
  Object : Type
  code : Object → Word
  semantic : Object → X → Y
  valid : Object → Prop

structure Simulation {X Y : Type} (A B : Presentation X Y) where
  map : A.Object → B.Object
  printer : Prints A.code (B.code ∘ map)
  valid : ∀a,A.valid a→B.valid (map a)
  semantic : ∀a,A.valid a→B.semantic (map a)=A.semantic a

def Simulation.then_ {X Y : Type} {A B C : Presentation X Y}
    (s : Simulation A B) (t : Simulation B C) : Simulation A C where
  map:=t.map ∘ s.map
  printer:=s.printer.then_ (t.printer.reindex s.map)
  valid:=fun a h=>t.valid _ (s.valid a h)
  semantic:=fun a h=>(t.semantic _ (s.valid a h)).trans (s.semantic a h)

structure Compiler {X Y : Type} (A N : Presentation X Y)
    (guarantee : (X → Y) → N.Object → Prop) where
  map : A.Object → N.Object
  printer : Prints A.code (N.code ∘ map)
  valid : ∀a,A.valid a→N.valid (map a)
  semantic : ∀a,A.valid a→N.semantic (map a)=A.semantic a
  promised : ∀a,A.valid a→guarantee (A.semantic a) (map a)

def Compiler.precompose {X Y : Type} {A B N : Presentation X Y}
    {guarantee : (X → Y) → N.Object → Prop} (c : Compiler B N guarantee)
    (s : Simulation A B) : Compiler A N guarantee where
  map:=c.map ∘ s.map
  printer:=s.printer.then_ (c.printer.reindex s.map)
  valid:=fun a h=>c.valid _ (s.valid a h)
  semantic:=fun a h=>(c.semantic _ (s.valid a h)).trans (s.semantic a h)
  promised:=fun a h=>by
    have yes:=c.promised _ (s.valid a h)
    rwa [s.semantic a h] at yes

theorem compiler_iff {X Y : Type} (A B N : Presentation X Y)
    (guarantee : (X → Y) → N.Object → Prop)
    (native_to_boolean : Simulation A B) (boolean_to_native : Simulation B A) :
    Nonempty (Compiler A N guarantee) ↔ Nonempty (Compiler B N guarantee) := by
  constructor
  · rintro ⟨c⟩;exact ⟨c.precompose boolean_to_native⟩
  · rintro ⟨c⟩;exact ⟨c.precompose native_to_boolean⟩

theorem paid_lengths {X Y : Type} {A N : Presentation X Y}
    {guarantee : (X → Y) → N.Object → Prop} (c : Compiler A N guarantee) :
    ∃C e : ℕ,∀a,(N.code (c.map a)).length≤C*((A.code a).length+1)^e := c.printer.size_bound

#print axioms compiler_iff
#print axioms paid_lengths
end Paper7.GenericNative.NormalForms
