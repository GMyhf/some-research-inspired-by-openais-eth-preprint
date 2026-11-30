import Paper7.OrdinaryMenuMarkerEnumeration
import Paper7.OrdinaryMenuMarkerCounts
import Paper7.FinitePrecisionMarkerGeometry
import Paper7.AlgebraSourceCap
/-! The same fixed vector is used at every selected group and retained node
of an arbitrary source packing and for every point or mode of that group. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open NativeNetwork NativePackets NativeTiles NativeCauchy ModeLabels SelectedRows SourceSeats
open scoped Classical BigOperators
variable {R:Type} [CommRing R] {n a B r:ℕ} {N:Net R} {bits:Fin n→Bool}
variable (F:Packing (host N bits) a B)
structure Query where
  d:Fin a
  O:Ownership F d.val r
  t:FinitePrecision.Word (a+1)
  g:Fin r
  active:Active d.val t
namespace Query
variable {F} (q:Query (r:=r) F)
abbrev I:=Kept F q.O q.t q.g
abbrev size:=Fintype.card q.I
abbrev rank_:Fin q.size≃q.I:=public_order F q.O q.t q.g
def sheet:Sheet (Fin q.size) n:=
  (tests F q.O q.t q.g (MarkerGeometry.active_ne_zero _ q.active)).along q.rank_
theorem floor_size:Fintype.card (Site F q.O q.g)≤q.size+2*Fintype.card N.E:=eligible_size F q.O q.t q.g
theorem wire_size:q.size≤Fintype.card (host N bits).E:=
  (Fintype.card_subtype_le _).trans (Fintype.card_le_of_injective _ (left_injective F q.O q.g))
def bads (x:Tape n):Finset (Site F q.O q.g):=Finset.univ.filter (bad N (literal x) (recolor F _) (colors F q.O _) q.t q.g)
theorem actual_hits (x:Tape n):q.sheet.hits x≤(q.bads x).card:=by
  apply Finset.card_le_card_of_injOn (fun i=>(q.rank_ i).val)
  · intro i hi;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      forced F q.O q.t q.g (MarkerGeometry.active_ne_zero _ q.active) x (q.rank_ i) (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h;exact q.rank_.injective (Subtype.ext h)
theorem row_count:Fintype.card (Site F q.O q.g)=Fintype.card {e:(host N bits).E//q.O.rg ((host N bits).left e)=q.g}:=by
  classical
  let row (i:Site F q.O q.g):{e:(host N bits).E//q.O.rg ((host N bits).left e)=q.g}:=⟨leftWire F q.O q.g i,q.O.row_in ..⟩
  apply Fintype.card_congr (Equiv.ofBijective row ?_)
  constructor
  · intro i j eq_;exact left_injective F q.O q.g (congrArg Subtype.val eq_)
  · rintro ⟨e,h⟩;obtain ⟨p,g,i,eq_⟩:=row_rep F q.O e;subst e
    have gs: g=q.g:=(q.O.row_in p g i).symm.trans h
    subst g;exact ⟨⟨p,i⟩,rfl⟩
theorem returned (x:Tape n) (k:ℕ) (lower:k≤(q.bads x).card) (s:Symbols B r)
    (labels:Printed q.O.tiles s) {m:ℕ} (β:Address s q.d m) (z:R) (φ:TruncatedProbeMenu.Base→+*R):
    (2:R)^k∣contraction (SelectedRecurrence.childNet s q.d.isLt q.t z (recolor F (literal x))
      (colors F q.O (literal x)) β q.g):=
  (pow_dvd_pow (2:R) lower).trans (returns N (literal x) (recolor F _) (colors F q.O _) q.t q.g s q.d.isLt z φ labels q.active β)
end Query
variable {F} {m:ℕ} (qs:Fin m→Query (r:=r) F)
def agreed:Tape n:=assign (fun j=>(qs j).size) (fun j=>(qs j).sheet)
theorem all_forced (M:ℕ) (pr:0<r) (count:Fintype.card (host N bits).E=M)
    (groups:∀j,M≤(2*r)*(qs j).size) (room:1024*m*r^2≤M) (j:Fin m):
    M≤16*r*((qs j).bads (agreed qs)).card:=by
  have env (i:Fin m):(qs i).size≤M:=(qs i).wire_size.trans_eq count
  have fit:=small_ledger (fun i=>(qs i).size) M r j env (groups j) room pr
  have h:=fixed_hits (fun i=>(qs i).size) (fun i=>(qs i).sheet) j fit
  have step:=Nat.mul_le_mul_left (2*r) (h.trans (Nat.mul_le_mul_left 8 ((qs j).actual_hits (agreed qs))))
  exact (groups j).trans (step.trans_eq (by ring))
end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.Query.returned
#print axioms Paper7.OrdinaryMenuMarkers.all_forced
