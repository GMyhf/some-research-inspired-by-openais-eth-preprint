import Paper7.FinitePrecisionOracleChoices
import Paper7.AlgebraFrozenFrame

/-! A native created entry has a single immutable coordinate-counting
description at every descendant. Inherited endpoints keep their exact
entry origin through arbitrarily many actual attached child networks. -/

namespace Paper7.NativeCount

open FinitePrecision NativeNetwork NativePackets NativeTiles NativeShadow SelectedRows SelectedPacket
  ModeLabels PacketCount Finset TruncatedProbeMenu
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {S A R:Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]
  (D:NativeShadow.Order S A R) (N₀:Net A)

/-- The three disjoint ways in which a raw scalar entry can have
arisen. A posted entry names its birth frame and evaluates exactly
one local packet at the original creation precision. -/
inductive Origin : A→Prop
  | initialLeft (v:N₀.V) (x:N₀.E→Bool) : Origin (N₀.lval v x)
  | initialRight (v:N₀.W) (x:N₀.E→Bool) : Origin (N₀.rval v x)
  | packet {N:Net A} (G:Frozen S N) (p:ℕ) (t:G.Point) (j:G.Probe) (β:G.Choice p t)
      (g:Fin 64) (k:Fin G.B) (x:Bits (G.views t).tiles g) :
      Origin (G.posted D p t j β g k x)

/-- A chosen address path in the actual finite recursion, with
heterogeneous working precisions and retained mode tuples. -/
inductive Descendant : ℕ→Net A→Prop
  | root : Descendant 0 N₀
  | child {depth:ℕ} {N:Net A} (previous:Descendant depth N) (G:Frozen S N) (p:ℕ)
      (t:G.Point) (j:G.Probe) (β:G.Choice p t) (g:Fin 64) : Descendant (depth+1) (G.child D p t j β g)

theorem origins {depth:ℕ} {N:Net A} (path:Descendant D N₀ depth N) :
    (∀(v:N.V) (x:N.E→Bool),Origin D N₀ (N.lval v x)) ∧
    (∀(w:N.W) (x:N.E→Bool),Origin D N₀ (N.rval w x)) := by
  induction path with
  | root=>exact ⟨.initialLeft,.initialRight⟩
  | child previous G p t j β g ih=>
    constructor
    · rintro (v|w) x
      · exact ih.1 v.val _
      · exact ih.2 w.val _
    · intro k x;exact .packet G p t j β g k _

variable {I:Type} [Fintype I] [Algebra Base S] (b:Module.Basis I Base S)

omit [CommRing A] in
/-- Direct threshold-count description of the bytes that are frozen
at birth. Subsequent canonical extension reads these same numbers. -/
theorem posted_coordinates {N:Net A} (G:Frozen S N) (p:ℕ) (t:G.Point) (j:G.Probe) (β:G.Choice p t)
    (g:Fin 64) (k:Fin G.B) (x:Bits (G.views t).tiles g) (i:I) :
    let L:=(G.views t).tiles
    let q:=G.index p t+1
    let z:=NativeWords.reduce S q (G.probes t j)
    let ex:=fromPick (G.symbols t) β.val
    let inp:=packetBits L g x k
    b.repr (NativeWords.least b q (entry L (G.symbols t) (G.depth_lt t) t.val z ex k g inp)) i=
      ((Nat.card {u:Picks L (G.symbols t) k g×(Fin q→Bool) //
        FiniteThreshold.number u.2<(coordinate b q i (PacketCount.weight L (G.symbols t) (G.depth_lt t) t.val z ex k g inp u.1)).val}:FinitePrecision.Word q).val:Base) := by
  dsimp only
  rw [canonical_answer,packet_paths]

/-- The exact integer count of a single outer witness relation gives
a specified reduced coordinate of any numerical descendant contraction. -/
theorem descendant_coordinate {N:Net S} (p:ℕ) (i:I) :
    coordinate b p i (NativeWords.reduce S p (contraction N))=
      (Nat.card {v:(N.E→Bool)×(Fin p→Bool) //
        FiniteThreshold.number v.2<(coordinate b p i (NativeWords.reduce S p
          ((∏a,N.lval a v.1)*∏a,N.rval a v.1))).val}:FinitePrecision.Word p) := by
  rw [contraction,map_sum]
  exact threshold_paths b p i _

end Paper7.NativeCount

namespace Paper7.PacketCount

open FinitePrecision NativePackets NativeTiles ModeLabels SelectedRows SelectedPacket NativeCount
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {a B d groups n p:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups) (small:d<a)
  (t:Word (a+1)) {A I:Type} [CommRing A] [Algebra TruncatedProbeMenu.Base A] [Fintype I]
  (b:Module.Basis I TruncatedProbeMenu.Base A) (z:NativeWords.Word A p) (β:Address s d n)

theorem binary_paths (q:Fin B) (g:Fin groups) (x:PBits L q g) (i:I) :
    coordinate b p i (entry L s small t z β q g x)=
      (Nat.card {u:Raw L q g n × (Fin p→Bool) //
        Valid L s u.1 ∧ FiniteThreshold.number u.2 <
        (coordinate b p i (weight L s small t z β q g x (readChoices L s u.1))).val}:Word p) := by
  rw [packet_paths]
  congr 1
  apply Nat.card_congr
  exact {
    toFun := fun u=>⟨(encodeChoices L s u.val.1,u.val.2),encoding_valid L s u.val.1,by simpa only [read_write] using u.property⟩
    invFun := fun u=>⟨(readChoices L s u.val.1,u.val.2),u.property.2⟩
    left_inv := fun u=>Subtype.ext (Prod.ext (read_write L s u.val.1) rfl)
    right_inv := fun u=>Subtype.ext (Prod.ext (write_read L s u.val.1 u.property.1) rfl) }

#print axioms binary_paths
#print axioms NativeCount.origins
#print axioms NativeCount.descendant_coordinate

end Paper7.PacketCount
