import NativeModeExecute
import Paper7.NativePublicBinaryFiles
import TrackGather

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsActive NativeDfsControl.Files NativeDfsControl.Archive
open NativeVertexIngress (Packet book_for payload)
open SharpETH.Compact.ActualTrack (gather gathered)

def graphSite {X : Type} (src : X → List Bool) (s : X × Nat) :=
  pair (src s.1) (tally s.2)

def graphStamp {X : Type} (G : X → OriginalGraph)
    (table : ∀ a : X, Fin ((G a).V+(G a).H) → Packet) (s : X × Nat) :=
  stamp (List.ofFn (FiniteThreshold.digits (G s.1).width
    (min ((G s.1).V+(G s.1).H) s.2))) (payload (G s.1) (table s.1) s.2)

/-- Generalize the frozen original descriptor collector to an arbitrary
physical vertex list. The caller still proves the literal packets, widths
and count are produced by ordinary subroutines from the same source. -/
theorem actual_graph_descriptor {X : Type} (src : X → List Bool) (G : X → OriginalGraph)
    (table : ∀ a : X, Fin ((G a).V+(G a).H) → Packet)
    (width : Prints src (fun a=>tally (G a).width))
    (count : Prints src (fun a=>tally ((G a).V+(G a).H)))
    (positive : ∀ a : X, 0<(G a).V+(G a).H)
    (packet : Computes (graphSite src) (fun s=>payload (G s.1) (table s.1) s.2)) :
    Computes src (fun a=>book_for (G a) (table a)) := by
  let base := graphSite src
  let size := fun a : X => (G a).V+(G a).H
  let v := fun s : X × Nat => payload (G s.1) (table s.1) s.2
  let p := copy base
  let w := p.first.then_ (width.reindex Prod.fst)
  let n := p.first.then_ (count.reindex Prod.fst)
  have c : Prints base (fun s=>tally (min (size s.1) s.2)) :=
    ActualPascal.smaller n p.second
  have fits (s : X × Nat) : min (size s.1) s.2<2^(G s.1).width := by
    have b : size s.1<(G s.1).width := by
      change (G s.1).V+(G s.1).H <
        7*((G s.1).V+(G s.1).H)+24*(G s.1).E+1
      omega
    exact (min_le_left ..).trans_lt ((Nat.lt_two_pow_self (n:=size s.1)).trans_le
      (Nat.pow_le_pow_right (by decide) b.le))
  have key := NativePublicNumbers.binary_from base (fun s=>(G s.1).width)
    (fun s=>min (size s.1) s.2) fits w c
  have one : Computes base (graphStamp G table) :=
    (key.computes.both packet).then_
      (annotated (fun s : X × Nat=>CircuitEncoding.Code.field (G s.1).width
        (min (size s.1) s.2)) v).computes
  have more_ : Prints src (fun a=>tally (size a-1)) := by
    apply ((count.both (constant src [true])).then_
      (difference (fun a : X=>tally (size a)) (fun _=>[true]))).congr
    intro a
    simp [tally]
  let go := gather src (fun a=>size a-1) (fun a j=>graphStamp G table (a,j)) one
  apply (((more_.both (copy src)).computes).then_ go).congr
  intro a
  change gathered (fun a j=>graphStamp G table (a,j)) a (size a-1+1) = book_for (G a) (table a)
  rw [Nat.sub_add_cancel (Nat.succ_le_iff.mpr (positive a))]
  unfold gathered book_for book frames
  simp only [List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  unfold graphStamp
  rw [min_eq_right (Nat.le_of_lt (List.mem_range.mp hi))]

#print axioms actual_graph_descriptor
end SharpETH.Compact.NeutralPadding
