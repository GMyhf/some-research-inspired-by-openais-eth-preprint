import Paper7.FinitePrecisionGraphRename
import Paper7.AlgebraNativePublicFamily

/-! A physical graph isomorphism preserves the actual integral child
with its already posted canonical packet values. This applies before
word reduction and does not identify graphs merely by their counts. -/
noncomputable section
namespace Paper7.NativeRename
open NativeNetwork NativePackets NativeTiles NativePacketSum NativeShadow
open scoped Classical BigOperators

variable {R : Type} [CommRing R] {N C : Net R} {a B d r : ℕ}
  (e : Iso N C) (F : Packing N a B) (O : Ownership F d r)

def attached (g : Fin r) (T : Fin B→Bits O.tiles g→R) (locality : PacketLocal F O g T) : Net R :=
  attach (transport e F) (owners e F O) g T locality

theorem attached_returns (g : Fin r) (T : Fin B→Bits O.tiles g→R)
    (locality : PacketLocal F O g T) :
    contraction (attached e F O g T locality)=contraction (attach F O g T locality) := by
  rw [attached,attached_contraction,attached_contraction]
  apply Finset.sum_congr rfl
  intro x _
  change (retainedRow (transport e F) (owners e F O) g x.1*
      retainedCol (transport e F) (owners e F O) g x.2)*_=
    (retainedRow F O g x.1*retainedCol F O g x.2)*_
  rw [row_factor,col_factor]

variable {S L : Type} [CommRing S] [CommRing L] [Algebra ℚ L]
  (D : NativeShadow.Order S R L) (G : Frozen S N)

def postedChild (q : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice q t) (g : Fin 64) : Net R :=
  attached e G.F (G.views t) g (G.posted D q t j β g) (G.posted_local D q t j β g)

theorem posted_returns (q : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice q t) (g : Fin 64) :
    contraction (postedChild e D G q t j β g)=contraction (G.child D q t j β g) :=
  attached_returns e G.F (G.views t) g (G.posted D q t j β g) (G.posted_local D q t j β g)

theorem posted_words (q : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice q t) (g : Fin 64) :
    NativeWords.reduce R (G.index q t+1) (contraction (postedChild e D G q t j β g))=
      NativeWords.reduce R (G.index q t+1) (contraction (G.child D q t j β g)) :=
  congrArg (NativeWords.reduce R (G.index q t+1)) (posted_returns e D G q t j β g)

end Paper7.NativeRename
#print axioms Paper7.NativeRename.attached_returns
#print axioms Paper7.NativeRename.posted_returns
#print axioms Paper7.NativeRename.posted_words
