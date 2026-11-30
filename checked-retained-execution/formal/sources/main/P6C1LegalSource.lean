import P6C1DualRailCompiler

/-! The manuscript's local-table hypothesis, with fixed legal addresses.
Signal-dependent input functions may enter the circuit only by reading
these addresses. -/
namespace Paper6.C1
set_option autoImplicit false
set_option warningAsError true
set_option Elab.async false

universe u w x
variable {J : Type u} {A : Type w} {R : Type x}

structure FixedRawTable (J : Type u) (Address : Type w) where
  address : J → Bool → Address
  legal : Address → Prop
  admitted : ∀ j rail, legal (address j rail)
  lookup : (J → Bool) → Address → Bool
  reads : ∀ s j rail, lookup s (address j rail) = (if rail then s j else !(s j))

def FixedRawTable.rail [Zero R] [One R] (table : FixedRawTable J A)
    (s : J → Bool) (j : J) (rail : Bool) : R :=
  bitValue (table.lookup s (table.address j rail))

theorem FixedRawTable.two_rails [Zero R] [One R] (table : FixedRawTable J A)
    (s : J → Bool) (j : J) :
    (table.rail (R:=R) s j true, table.rail (R:=R) s j false) = bitPair (s j) := by
  simp [FixedRawTable.rail, table.reads, bitPair]

theorem FixedRawTable.arithmetic_correct [Semiring R] {n : ℕ}
    (table : FixedRawTable J A) (C : BoolCircuit J n) (s : J → Bool) :
    ∀ i : Fin n, (compile C).read (table.rail (R:=R) s) i = bitPair (C.eval s i) :=
  compile_correct C s (table.rail (R:=R) s) (FixedRawTable.two_rails table s)

#print axioms FixedRawTable.rail
#print axioms FixedRawTable.two_rails
#print axioms FixedRawTable.arithmetic_correct

end Paper6.C1

