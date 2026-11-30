import Paper7.OrdinaryMenuMarkerCertificate

/-! Replace all hard input tables on their original vertex/port types.
The graph-only marker search uses the same row and shifted-column names,
the same bit decisions, and the same shared vector for every such input. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open NativeNetwork NativePackets ModeLabels
open scoped Classical
variable {R:Type} [CommRing R] {n a B r m:ℕ} {N:Net R} {bits:Fin n→Bool}
variable (L:(v:N.V)→({e:N.E//N.left e=v}→Bool)→R) (H:(v:N.W)→({e:N.E//N.right e=v}→Bool)→R)
abbrev retabled:=ofTables N.left N.right L H
variable (F:Packing (host N bits) a B)
def tablePack:Packing (host (retabled L H) bits) a B:=⟨F.P,F.M,F.rowWire,F.colWire,F.aligns⟩
abbrev tableColors {d:ℕ} (O:Ownership F d r):Ownership (tablePack L H F) d r:=⟨O.tiles,O.rg,O.cg,O.row_in,O.col_in⟩
def tableQuery (q:Query (r:=r) F):Query (r:=r) (tablePack L H F):=⟨q.d,tableColors L H F q.O,q.t,q.g,q.active⟩
variable (qs:Fin m→Query (r:=r) F)
theorem same_bads (q:Query (r:=r) F) (x:Tape n):(tableQuery L H F q).bads x=q.bads x:=rfl
theorem same_tape (M:ℕ) (pr:0<r) (count:Fintype.card (host N bits).E=M)
    (groups:∀j,M≤(2*r)*(qs j).size) (room:1024*m*r^2≤M) (j:Fin m):
    M≤16*r*((tableQuery L H F (qs j)).bads (agreed qs)).card:=by
  rw [same_bads];exact all_forced qs M pr count groups room j
theorem same_wires (i:Fin B) (j:Fin (F.P.rows i)):(tablePack L H F).rowWire ⟨i,j⟩=F.rowWire ⟨i,j⟩:=rfl
end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.same_tape
