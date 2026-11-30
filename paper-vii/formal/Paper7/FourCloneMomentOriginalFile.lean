import Paper7.FourCloneMomentPublicDecoder
import Paper7.FourCloneMomentPublicCodes
import Paper7.FourCloneMomentLayoutBudget
import Paper7.FourCloneMomentNeutral
import Paper7.FourCloneMomentTriangleGraph

/-! Specialize the public order and decoder to the formula's original
size, one jet coordinate, the native scheduled precision, and the
physical graph's own vertex and edge identifiers. -/
noncomputable section
namespace Paper7.FourCloneMoment.OriginalFile
open CNF Label FinitePrecision NativeNetwork NativePackets ModeLabels Locations PermissionSchedule
open scoped Classical BigOperators Polynomial
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3)
variable {N E X:ℕ} (vertex:V≃Fin N) (edge:G≃Fin E) (external:K≃Fin X)
def k:ℕ:=2*appendixDepth (inputSize G)-1
def precision:ℕ:=NativeMersenne.Budget.width (Fintype.card (Wire G)) (appendixDepth (inputSize G)) (initialPrecision V)
def numbering:Fin (Fintype.card (Wire G))≃Wire G:=
  let e:=Codes.wire G vertex edge;(finCongr ((Fintype.card_congr e).trans (Fintype.card_fin _))).trans e.symm
abbrev alphabet:=Codes.letters (k G)
abbrev blocks:=Codes.keys G vertex edge external
def tape:=draw G key regular (blocks G vertex edge external) (alphabet G) (by exact Nat.mul_pos (by positivity) (by decide))
abbrev ids:=numbering G vertex edge
abbrev layout {R:Type} [CommRing R] (σ:V→Bool):=actual (R:=R) G key regular σ (ids G vertex edge) (tape G key regular vertex edge external)
abbrev ownership {R:Type} [CommRing R] (σ:V→Bool):=sheet (R:=R) G key regular σ (ids G vertex edge) (tape G key regular vertex edge external)
abbrev symbols:=symbols_ G key regular (ids G vertex edge) (tape G key regular vertex edge external)
omit [Fintype K] in
theorem print_ {R:Type} [CommRing R] (σ:V→Bool):
    Printed (ownership (R:=R) G key regular vertex edge external σ).tiles (symbols G key regular vertex edge external):=Packed.printed .. 
omit [DecidableEq V] in
theorem depth (large:4≤appendixDepth (inputSize G)):k G+1=2*appendixDepth (inputSize G):=by unfold k;omega
include regular in
theorem width_ (large:4≤appendixDepth (inputSize G)):
    7*Fintype.card (Wire G)+2^(k G+1)*((2^(k G+1)).log2+1)<precision G:=by
  rw [depth G large];exact (schedule G regular large).2.2.2.1
variable {f:(Word (precision G))[X]} (hf:f.Monic) (hd:0<f.natDegree) (σ:V→Bool)
variable (large:4≤appendixDepth (inputSize G))
abbrev board:=layout (R:=NativeWord.Root f) G key regular vertex edge external σ
abbrev places:=ownership (R:=NativeWord.Root f) G key regular vertex edge external σ
abbrev record:=print_ (R:=NativeWord.Root f) G key regular vertex edge external σ
abbrev base:=baseWords G regular hf σ (board G key regular vertex edge external σ) (places G key regular vertex edge external σ)
  (symbols G key regular vertex edge external) (Nat.zero_lt_succ _)
abbrev values:=pinWords G regular hf σ (board G key regular vertex edge external σ) (places G key regular vertex edge external σ)
  (symbols G key regular vertex edge external) (Nat.zero_lt_succ _) (width_ G regular large)
def restored:V→Bool:=interpret G regular σ (board G key regular vertex edge external σ) (places G key regular vertex edge external σ)
  (symbols G key regular vertex edge external) (record G key regular vertex edge external σ)
  (base G key regular vertex edge external hf σ) (values G key regular vertex edge external hf σ large)
include hd in
theorem signs (pairs:twoPins key):restored G key regular vertex edge external hf σ large=σ:=by
  let id:=ids G vertex edge;let keys:=blocks G vertex edge external;let letters:=alphabet G
  have pos:0<64^(k G)*(64*(63*(64*63))):=Nat.mul_pos (by positivity) (by decide)
  have shape:=physical G key regular id keys letters pos pairs (depth G large) large
  have ends:=seats_valid (R:=NativeWord.Root f) G key regular id keys letters pos pairs (depth G large) large σ
  apply read_pins G regular hf hd σ _ _ _ (Nat.zero_lt_succ _) _ ends.1 shape.2.1 (width_ G regular large) ends.2.1
  exact pin_crosses (R:=NativeWord.Root f) G key regular σ id (tape G key regular vertex edge external)
omit [Fintype K] in
theorem size_of_file:
    (∑t,(positions G regular σ (board (f:=f) G key regular vertex edge external σ) (places G key regular vertex edge external σ) t).card)+64=N+64:=by
  rw [Locations.count];have eq_:=Fintype.card_congr vertex;simpa using eq_
end Paper7.FourCloneMoment.OriginalFile
#print axioms Paper7.FourCloneMoment.OriginalFile.signs
#print axioms Paper7.FourCloneMoment.OriginalFile.size_of_file
