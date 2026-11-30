import RaggedRecordReader

/-! One real equality-chain rewrite on the current occurrence suffix.
The output pair contains the committed three-word row and residual suffix. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files

structure ChainStepInput where
  x : Word
  y : Word
  rest : List Word
  variableId : Nat
  linkOrdinal : Nat

def internalWireKey (v j : Nat) : Word := true::pair (tally v) (tally j)

def ChainStepInput.source (a : ChainStepInput) :=
  pair (serial (a.x::a.y::a.rest)) (pair (tally a.variableId) (tally a.linkOrdinal))

def ChainStepInput.wirekey (a : ChainStepInput) :=
  internalWireKey a.variableId a.linkOrdinal

theorem physical_chain_step :
    Computes ChainStepInput.source
      (fun a=>pair (serial [a.x,a.y,a.wirekey]) (serial (a.wirekey::a.rest))) := by
  let p := copy ChainStepInput.source
  have ext : Prints ChainStepInput.source (fun a=>pair a.x (pair a.y (serial a.rest))) :=
    p.first.congr (fun a=>by rw [serial_cons,serial_cons])
  have x := ext.first
  have y := ext.second.first
  have remain := ext.second.second
  have wire : Prints ChainStepInput.source ChainStepInput.wirekey :=
    ((constant ChainStepInput.source [true]).append p.second).congr (fun _=>rfl)
  let empty := constant ChainStepInput.source []
  have commit := x.both (y.both (wire.both empty))
  have next := wire.both remain
  exact (commit.both next).computes.congr (fun a=>by
    rw [serial_cons,serial_cons,serial_cons,serial_cons]
    rfl)

#print axioms physical_chain_step
end
end SharpETH.Fixed.Producer
