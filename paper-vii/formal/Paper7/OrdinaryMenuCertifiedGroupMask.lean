import Paper7.OrdinaryMenuBoundaryCanonicalGroups
import Paper7.OrdinaryMenuOrdinalNativeWords

/-! One physical transport of a posted basis-coordinate word. Renaming
the actual factors and wires preserves the nominal ring and the child
value on every source-native address. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic
open SourceSeats SourceFormula SourceFilling SourceHost NativeNetwork NativePackets NativeMesh NativeShadow
open scoped Classical
variable {A S R:Type} [CommRing A] [CommRing S] [CommRing R] [Algebra ℚ R] [Algebra TruncatedProbeMenu.Base A]
  {I:Type} [Fintype I] (D:NativeShadow.Order S A R) (basis:Module.Basis I TruncatedProbeMenu.Base A)
theorem Boundary.CanonicalWords.transport {N C:Net A} (e:NativeRename.Iso N C) (F:Frozen S N) {k:ℕ}
    (hold:Boundary.CanonicalWords D basis F k):Boundary.CanonicalWords D basis (NativeRename.certified e F) k:=by
  intro p t j β g
  let Z:=NativeRename.certified e F
  have eq_:NativeWords.reduce A (F.index p t+1) (NativePublicTerminal.lift D Z basis p t j β g)=
      NativeWords.reduce A (F.index p t+1) (NativePublicTerminal.lift D F basis p t j β g):=
    (NativePublicTerminal.lift_word D Z basis p t j β g).trans
      ((NativeRename.certified_word e D F p t j β g).trans (NativePublicTerminal.lift_word D F basis p t j β g).symm)
  exact (congrArg (fun x=>(2:NativeWords.Word A (F.index p t+1))^k∣x) eq_).mpr (hold p t j β g)

namespace NumberedRoot
variable {a h u:ℕ} {E V:Type} [Fintype E] [Fintype V]
  (own:E×Bool→V) (l:V→SourceSeats.Word a 64) (c:E→SourceSeats.Word a 64)
  (T:OrdinaryMenu.Tensors own A) (names:OrdinaryMenuPublic.Order E) (ha:0<a)
  (fit:∀x y,adjust (oldLoad own l c x y)≤SourceSeats.height a (OrdinaryMenu.baselineQuarter a h))
  (hu:0<u) (ua:u≤a) (room:u≤Observations.mass a h)
  (nodes:Points a u→Fin (Observations.mass a h*(2^(a+1)-1)+1)→S) (sep:∀t,NativeProbes.Separated (nodes t))
theorem canonical_mask:Boundary.CanonicalWords D basis (frozen own l c T names ha fit hu ua room nodes sep)
    (Observations.mass a h/(16*64)):=fun p t j β g=>
  canonical_divides own l c T names ha fit (RingHom.id A) hu ua room nodes sep D basis p t j β g
end NumberedRoot
end Paper7.OrdinaryMenuPublic
#print axioms Paper7.OrdinaryMenuPublic.Boundary.CanonicalWords.transport
#print axioms Paper7.OrdinaryMenuPublic.NumberedRoot.canonical_mask
