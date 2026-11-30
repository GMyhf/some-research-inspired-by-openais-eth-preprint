import Paper7.NativeBarrierRetainedRows

namespace Paper7.NativeBarrier
open NativeNetwork NativePackets NativeTiles Finset
attribute [local instance] Classical.propDecidable
variable {I J R:Type} [Fintype I] [Fintype J] [CommRing R]
variable (T:(I→Bool)→R) (row:I⊕J→Bool→R) (pin:J→Bool)
variable {a B d r:ℕ} (F:Packing (star T row pin) a B) (O:Ownership F d r)

theorem retained_pin (g:Fin r) (x:ColBits O.tiles g) (nz:retainedCol F O g x≠0)
    (j:J) (own:O.cg (.inr j)=g):colEmbed F O g x (.inr j)=pin j:=by
  by_contra bad
  apply nz
  unfold retainedCol
  apply prod_eq_zero (mem_univ (⟨.inr j,own⟩:{v:(star T row pin).W//O.cg v=g}))
  exact if_neg bad

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrier.retained_pin
