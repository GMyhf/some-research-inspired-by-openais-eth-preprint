import SharpFlowerNativeTreeExact
import SharpFlowerRuntimeFuel

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open ETHSharpOuter.SparseDfs
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
variable {k : ℕ}

/-- Construct the actual source packet carrying the current native row image
and the driver-selected tail and arithmetic accumulator. No ghost tree
or completed history is serialized. -/
def Legal.carried (x : Legal (k:=k)) (tail : List Bool) (a : Addition) : TotalStream k :=
  TotalStream.ofImage x.vars x.M x.fuel x.mpos tail a x.rows x.wide x.reduced

def Legal.frame (x : Legal (k:=k)) : RuntimeFrame x.vars k :=
  ⟨x.fuel,x.canonical.vector,x.canonical.len⟩

def Legal.header (x : Legal (k:=k)) : List Bool := pair (tally x.vars) (tally x.M)

theorem Legal.carried_ready (x : Legal (k:=k)) (tail : List Bool) (a : Addition) :
    (x.carried tail a).ready ↔ x.packet.ready := Iff.rfl

theorem Legal.carried_input (x : Legal (k:=k))
    (tree : Paper7.MainSparse.Tree (Fin x.vars)) (tail : List (RuntimeNode (Fin x.vars) x.vars k))
    (a : Addition) :
    (x.carried (RuntimeFrame.stackWord (tail.map Prod.fst)) a).input =
      false::RuntimeNode.file x.header a.width ((x.frame,tree)::tail,a.old) := by
  rfl

theorem Legal.leaf_event (x : Legal (k:=k))
    (terminal : ∀ c H, ¬violation x.form x.M c H)
    (tail : List (RuntimeNode (Fin x.vars) x.vars k)) (a : Addition) :
    (x.carried (RuntimeFrame.stackWord (tail.map Prod.fst)) a).output =
      Event.wire (.inr (RuntimeNode.leafWire x.header a.width x.frame tail a.old a.leaf)) := by
  let y:=x.carried (RuntimeFrame.stackWord (tail.map Prod.fst)) a
  change y.output=_
  by_cases h : y.ready
  · have h₀ : x.packet.ready := h
    have no : ¬(y.positive h).good := fun yes=>terminal _ _ (x.live_optimum h₀ yes).valid
    rw [TotalStream.output,dif_pos h,StreamChoice.output,dif_neg no]
    rfl
  · rw [TotalStream.output,dif_neg h]
    rfl

theorem Legal.branch_event (x : Legal (k:=k)) (h : x.packet.ready)
    (more : (x.packet.positive h).good) (safe : clean x.form)
    (tail : List (RuntimeNode (Fin x.vars) x.vars k)) (a : Addition) :
    (x.carried (RuntimeFrame.stackWord (tail.map Prod.fst)) a).output =
      Event.wire (.inl (RuntimeNode.branchWire x.header a.width
        (x.child h more safe false).frame (x.child h more safe true).frame tail a.old)) := by
  let y := x.carried (RuntimeFrame.stackWord (tail.map Prod.fst)) a
  change y.output=_
  rw [TotalStream.output,dif_pos (show y.ready from h),StreamChoice.output,
    dif_pos (show (y.positive h).good from more)]
  rfl

#print axioms Legal.carried_input
#print axioms Legal.leaf_event
#print axioms Legal.branch_event
end ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
