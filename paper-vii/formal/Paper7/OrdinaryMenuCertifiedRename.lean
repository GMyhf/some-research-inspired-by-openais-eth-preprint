import Paper7.AlgebraNativePostedRename

/-! A certified original root is carried to the numbered literal file.
Every time, symbol, padding address, working precision and posted
representative is kept along with both original incidence bijections. -/
noncomputable section
namespace Paper7.NativeRename
open NativeNetwork NativePackets NativeMesh NativeShadow
variable {R S:Type} [CommRing R] [CommRing S] {N C:Net R} (e:Iso N C)
def padding {a B d:ℕ} (F:Packing N a B) (O:Ownership F d 64) (room:Padding F O):
    Padding (transport e F) (owners e F O) where
  capacity:=room.capacity
  row:=room.row
  col:=room.col
  padded:=by rw [←Fintype.card_congr e.edges];exact room.padded
def certified (G:Frozen S N):Frozen S C where
  a:=G.a
  B:=G.B
  u:=G.u
  ha:=G.ha
  hu:=G.hu
  hu_le:=G.hu_le
  F:=transport e G.F
  positive:=G.positive
  u_wires:=G.u_wires
  views t:=owners e G.F (G.views t)
  symbols:=G.symbols
  printed:=G.printed
  padding t:=padding e G.F (G.views t) (G.padding t)
  probes:=G.probes
  separated:=G.separated
omit [CommRing R] in
theorem certified_probe (G:Frozen S N) (t:G.Point) (j:G.Probe):
    (certified e G).probes t j=G.probes t j:=rfl
omit [CommRing R] in
theorem certified_owner (G:Frozen S N) (t:G.Point) (v:N.V):
    ((certified e G).views t).rg (e.rows v)=(G.views t).rg v:=by
  change (G.views t).rg (e.rows.symm (e.rows v))=_
  rw [Equiv.symm_apply_apply]
variable {L:Type} [CommRing L] [Algebra ℚ L] (D:NativeShadow.Order S R L)
theorem certified_child (G:Frozen S N) (p:ℕ) (t:G.Point) (j:G.Probe) (β:G.Choice p t) (g:Fin 64):
    contraction ((certified e G).child D p t j β g)=contraction (G.child D p t j β g):=
  posted_returns e D G p t j β g
theorem certified_word (G:Frozen S N) (p:ℕ) (t:G.Point) (j:G.Probe) (β:G.Choice p t) (g:Fin 64):
    NativeWords.reduce R ((certified e G).index p t+1) (contraction ((certified e G).child D p t j β g))=
      NativeWords.reduce R (G.index p t+1) (contraction (G.child D p t j β g)):=
  posted_words e D G p t j β g
end Paper7.NativeRename
#print axioms Paper7.NativeRename.certified
#print axioms Paper7.NativeRename.certified_child
#print axioms Paper7.NativeRename.certified_word
