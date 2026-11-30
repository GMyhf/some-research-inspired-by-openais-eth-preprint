import Paper7.AlgebraNativeChild

/-! Physical wire counts for the exact same source child graph that is
used in the recursive contraction semantics. -/

namespace Paper7.NativeNetwork

open NativePackets NativeTiles Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {R : Type} [CommRing R] {a B d : ℕ} {N : Net R} (F : Packing N a B) (O : Ownership F d 64)

omit [CommRing R] in
theorem wire_count : wires F.P=Fintype.card N.E := by
  simpa only [wires,Row,Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr F.rowWire

structure Padding (F : Packing N a B) (O : Ownership F d 64) where
  capacity : ℕ
  row : (g:Fin 64)→ChildRows F O g ↪ Fin capacity
  col : (g:Fin 64)→ChildCols F O g ↪ Fin capacity
  padded : 64*capacity≤3*Fintype.card N.E

omit [CommRing R] in
theorem child_shrinks (S : Padding F O) (hn : 0<Fintype.card N.E) (g : Fin 64) :
    8*Fintype.card (ChildEdge F O g)<Fintype.card N.E := by
  have hr := Fintype.card_le_of_injective _ (S.row g).injective
  have hc := Fintype.card_le_of_injective _ (S.col g).injective
  rw [Fintype.card_fin] at hr hc
  rw [Fintype.card_sum]; have hs := S.padded; omega

#print axioms wire_count
#print axioms child_shrinks

end Paper7.NativeNetwork
