import NativeModeGroupContents
import NativeModeGlobalCode

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata

theorem genuine_group_support (m : Mode) (w : Choices m) (side : Bool)
    (i : Fin m.a.J) :
    (m.group side i (encodedRoot m w)).result =
      true::(List.finRange (m.more side i+1)).flatMap
        (fun j=>(w (m.slot side i j)).bits) := by
  let G := m.group side i (encodedRoot m w)
  have good (j : Fin G.n) : NativeBlockGroup.good G j=true :=
    (block_exact_support m (encodedRoot m w) side i j
      (w (m.slot side i j)) (decoded_encodedRoot m w (m.slot side i j))).1
  change G.result=_
  rw [NativeBlockGroup.exact_valid_payload G good]
  apply congrArg (List.cons true)
  apply List.flatMap_congr
  intro j _
  exact (block_exact_support m (encodedRoot m w) side i j
    (w (m.slot side i j)) (decoded_encodedRoot m w (m.slot side i j))).2.1

#print axioms genuine_group_support
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
