import OrderedRowBridge
import Paper7.AlgebraSeatedWords

/-! The direct native backend, exact reduced contraction and frozen
diagonal scalar lie on the same actual run, subject only to the sorted
row/dispatcher certificates and the exact declared graph source file. -/
noncomputable section
namespace Paper7.DiagonalCompose
open DefinitionalCNF CNFCloning PermissionUniversalPath PermissionDiagonalOriginal
open NativeDfsActive.Direct NativeDfsLeaf NativeDfsControl
open CircuitLanguages Preparation ReductionLanguages
open scoped BigOperators

def compactWordNet {V : Type} [Fintype V] (G : CNF V) (j w : Nat) (full : Bool) :
    NativeNetwork.Net (FinitePrecision.Word w) :=
  SourceSeats.mapNet (weightedNetwork G (mat^(j+1)) (padScale G j w full))
    (Int.castRingHom (FinitePrecision.Word w))

theorem compactWordNet_value {V : Type} [Fintype V] (G : CNF V) (j w : Nat) (full : Bool) :
    NativeNetwork.contraction (compactWordNet G j w full) =
      (Int.cast (NativeNetwork.contraction (weightedNetwork G (mat^(j+1)) (padScale G j w full)))
        : FinitePrecision.Word w) := by
  change NativeNetwork.contraction (compactWordNet G j w full) =
    (Int.castRingHom (FinitePrecision.Word w))
      (NativeNetwork.contraction (weightedNetwork G (mat^(j+1)) (padScale G j w full)))
  unfold NativeNetwork.contraction
  simp only [map_sum,map_mul,map_prod]
  rfl

theorem checked_native_diagonal (LD : Decider) (lo : Fin LD.k) :
    ∃D : Decider, ∃o : Fin D.k, ∃C e : Nat,
    ∀(h : Problem) (T W : Nat), h.valid LD lo T W → h.g.ell=1 →
      ∀{V : Type} [Fintype V] [DecidableEq V] (G : CNF V)
      (j rank : Nat) (full : Bool),
      (2 : FinitePrecision.Word h.g.p)^(rank+1)=0 →
      OrderedRows h (compactWordNet G j h.g.p full) →
      let P := C*(h.source.length+1)^e
      ∃t ≤ (2^h.g.E+1)*(P+784*(h.g.V+h.g.H+1)*T),
      NativeDfsControl.FileCall.Returns D o (Fields.word h.source)
        (Fields.word (NativeBinary.encode h.g.p
          (if full then PermissionDiagonalProbe.probe G j h.g.p else word G j h.g.p rank))) t (P+256*W) := by
  obtain ⟨D,o,C,e,eval⟩ := charged_ordered_value LD lo
  refine ⟨D,o,C,e,?_⟩
  intro h T W valid one V fv de G j rank full nil ordered
  obtain ⟨t,ht,run_⟩ := eval h T W valid one _ ordered
  rw [compactWordNet_value, collapsed_value G j h.g.p rank full nil] at run_
  exact ⟨t,ht,run_⟩

/-- The same direct backend can target a different explicit clone G.
Only final count equivalence is then asserted, not frozen scalar equality. -/
theorem chronological_count {V : Type} [Fintype V] [DecidableEq V] (G : CNF V)
    (n w count : Nat) (full : Bool)
    (used : Function.Surjective (CNFCloning.owner G))
    (models : Fintype.card {x : V → Bool // Holds G x}=count)
    (bound : count≤2^n)
    (width : 8*PermissionDiagonalGeometry.mass_ G (n+1)<w) :
    let j := n+1
    let b := if full then PermissionDiagonalProbe.exterior G j w+b₃ G j w else b₃ G j w
    PermissionUniversalPathRead.read w (n+2) (k₀ G j) b (b₅ G j) 0
      (Fintype.card (Position G)) (NativeNetwork.contraction (compactWordNet G j w full)) =count := by
  dsimp only
  rw [compactWordNet_value]
  exact collapsed_recovers G n w count full used models bound width

#print axioms compactWordNet_value
#print axioms checked_native_diagonal
#print axioms chronological_count
end Paper7.DiagonalCompose
