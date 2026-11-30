import Paper7.OrdinaryMenuMarkerEnumeration
import Paper7.OrdinaryMenuMarkerQueries
/-! Read the forced row's own marker index and the possible shifted
marker directly from physical ports. The two concrete table fields
are those used by the conditional-expectation search. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open NativePackets NativeNetwork ModeLabels NativeCauchy
open scoped Classical
variable {R:Type} [CommRing R] {n a B r:ℕ} {N:Net R} {bits:Fin n→Bool}
  {F:Packing (host N bits) a B} (q:Query (r:=r) F)
def selfName (i:q.I):Fin n:=match h:leftWire F q.O q.g i.val with
  | .inl v=>False.elim (i.property.1 ⟨v,h⟩)
  | .inr j=>j
def nextName (i:q.I):Option (Fin n):=((lookup F q.O q.t q.g i.val).map (colWire F q.O q.g i.val)).bind Sum.getRight?
theorem first_name (i:q.I):selfName q i=first F q.O q.t q.g i:=by
  unfold selfName
  split
  next v h=>exact False.elim (i.property.1 ⟨v,h⟩)
  next j h=>exact Sum.inr_injective (h.symm.trans (first_at F q.O q.t q.g i))
theorem second_name (i:q.I):nextName q i=other F q.O q.t q.g i:=by
  unfold nextName other nextWire;rw [read_next]
def actualRow (i:Fin q.size):Row n:=
  ⟨selfName q (q.rank_ i),nextName q (q.rank_ i),by rw [first_name,second_name];exact (q.sheet.row i).distinct⟩
theorem fields (i:Fin q.size):actualRow q i=q.sheet.row i:=by
  rcases h:q.sheet.row i with ⟨j,k,hk⟩
  have l:=congrArg Row.first h;have c:=congrArg Row.second h
  change first F q.O q.t q.g (q.rank_ i)=j at l
  change other F q.O q.t q.g (q.rank_ i)=k at c
  simp only [actualRow,first_name,second_name,l,c]
end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.fields
