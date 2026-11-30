import Paper7.GlobalLayoutFrozenSwaps
import Paper7.AlgebraCompleteRoot

/-! The forced prefix is proved on the source seating and hence on each
transported frozen geometry. Each designated extreme uses an actual
unary clause at that named physical edge. -/
noncomputable section
namespace Paper7.GlobalLayout.Rename
open SourceSeats NativeNetwork NativePackets NativeMesh NativeShadow
open scoped Classical
variable {A S R:Type} [CommRing A] [CommRing S] [CommRing R] [Algebra ℚ R]
variable {a b u:ℕ} (N:Net A) (E:Seat a 64 b≃N.E) (row:N.V→Word a 64) (col:N.W→Word a 64)
    (cells:∀z:Seat a 64 b,(row (N.left (E z)),col (N.right (E z)))=cell z)
    (marks:∀q:Cell a 64,∀j:Fin b,∀s:Bool,Positive N (E ((q,(j,0)),extreme a s)))
    (ha:0<a) (hu:0<u) (ua:u≤a) (room:u≤wires (pack N E).P)
    (nodes:Points a u→Fin (wires (pack N E).P*(2^(a+1)-1)+1)→S) (sep:∀t,NativeProbes.Separated (nodes t))
local notation "geo" => SourceSeats.root N E row col cells ha hu ua room nodes sep
include marks in
theorem masked (D:Order S A R) (π:Auto N) (p:ℕ) (t:Points a u) (j:Fin (wires (pack N E).P*(2^(a+1)-1)+1)):
    (2:NativeWords.Word A (Frozen.index geo p t+1))^(64^a*64^a*b)∣ProbeAccess.word D (freeze π geo) p t j:=by
  rw [probe D geo π]
  exact chart_word N E row col cells marks (D.coeff.comp D.base) (Frozen.index geo p t) t
    (t.property.2.trans_le ua) (D.coeff (nodes t j))

variable {U:Type} [Fintype U] (M:Net A) (G:Frozen S (SourceHost.disjoint M (SourceHost.forced A U)))
theorem capacity_ (D:Order S A R) {k:ℕ} (hk:2*k≤Fintype.card U) (p:ℕ):
    Nat.card (Set.range (namedGeometry M hk G))=2^k ∧
    ∀(x y:Fin k→Bool) (t:G.Point) (j:G.Probe),
      ProbeAccess.word D (namedGeometry M hk G x) p t j=ProbeAccess.word D (namedGeometry M hk G y) p t j:=by
  refine ⟨named_count M hk G,?_⟩;intro x y t j;unfold namedGeometry;rw [probe,probe]
end Paper7.GlobalLayout.Rename
#print axioms Paper7.GlobalLayout.Rename.masked
#print axioms Paper7.GlobalLayout.Rename.capacity_
