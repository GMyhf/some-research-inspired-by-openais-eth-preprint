import Paper7.CircuitBlocksLocalPortOrder
namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open CircuitLanguages.Relativized
def pick (f:ℕ→Bool) (n:ℕ) (v:Fin (CompactRank.count f n)→Bool) (i:Fin n):Bool:=
  if h:f i.val=true then v (Ordinal.rank f n ⟨i,h⟩) else false

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.pick

