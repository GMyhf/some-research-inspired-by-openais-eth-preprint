import F5R62PhysicalEmit

/-! C1's physical F1 input family.  The switch signs vary arbitrarily in
the original uncontracted CNF while its full ordered port topology and the
positions of its switch rows remain fixed. -/
namespace Paper6.C1
open F5R60 F5R61 F5R62.PhysicalEmit

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option Elab.async false

variable {V E T : Type}

def withSwitchBits (G : RequestGraph V E T) (bits : V → Bool) : RequestGraph V E T :=
  { G with available := bits }

@[simp] theorem withSwitchBits_available (G : RequestGraph V E T) (bits : V → Bool) (v : V) :
    (withSwitchBits G bits).available v = bits v := rfl

/-- Keep the physical port tags in their original order, and forget only
the signs of the literals. -/
def rowPorts (r : Row V E T) : List (PhysicalVar V E T) :=
  r.map (fun l => l.var)

def clausePorts (F : CNF V E T) : List (List (PhysicalVar V E T)) :=
  F.map rowPorts

theorem switch_row_ports_independent (G : RequestGraph V E T) (bits : V → Bool) (a : V) :
    rowPorts (switchRow (withSwitchBits G bits) a) = rowPorts (switchRow G a) := rfl

section Actual

variable [DecidableEq V] [DecidableEq T]

theorem f1_emitted_port_topology_fixed (G : RequestGraph V E T) (bits : V → Bool)
    (v : Listing V) (e : Listing E) (t : Listing T) :
    clausePorts (f1ActualCNF (withSwitchBits G bits) v e t) =
      clausePorts (f1ActualCNF G v e t) := by
  have hcyc : cycleRows (generatedPrintedCycles (withSwitchBits G bits) v e t) v t =
      cycleRows (generatedPrintedCycles G v e t) v t := by rfl
  have hedg : edgeRows (withSwitchBits G bits) = edgeRows G := by rfl
  have htrl : tripleRows (withSwitchBits G bits) = tripleRows G := by rfl
  unfold f1ActualCNF clausePorts baseRows
  simp only [List.map_append, List.map_map, hcyc, hedg, htrl]
  rfl

end Actual

#print axioms withSwitchBits_available
#print axioms switch_row_ports_independent
#print axioms f1_emitted_port_topology_fixed
end Paper6.C1

