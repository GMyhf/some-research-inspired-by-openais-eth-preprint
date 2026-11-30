import Paper7.AlgebraPermissionDiagonalProbeRead

set_option maxHeartbeats 1500000

noncomputable section
namespace Paper7.DiagonalCompose
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
open DefinitionalCNF CNFCloning SourceFormula PermissionUniversalSoft
  PermissionUniversalPath PermissionDiagonalOriginal NativeNetwork

def weightedNetwork {V : Type} [Fintype V] (G : CNF V)
    (Q : Matrix Bool Bool Int) (scale : Int) : Net Int :=
  ofTables (sideOwner G) (fun e : Position G × Bool => (Sum.inr e.1 : Unit ⊕ Position G))
    (physicalTable G (fun _ _ => 1))
    (fun a x => match a with
      | .inl _ => scale
      | .inr e => Q (x ⟨(e,false),rfl⟩) (x ⟨(e,true),rfl⟩))

theorem weightedNetwork_value {V : Type} [Fintype V] [DecidableEq V] (G : CNF V)
    (Q : Matrix Bool Bool Int) (scale : Int) :
    contraction (weightedNetwork G Q scale) = scale * soft (formula G) Q := by
  classical
  unfold contraction soft formula
  simp only [weightedNetwork, ofTables]
  rw [Finset.mul_sum]
  apply Finset.sum_congr (Finset.ext (fun a => by simp))
  intro z _
  rw [Fintype.prod_sum_type]
  simp
  ring

def padScale {V : Type} [Fintype V] (G : CNF V) (j w : Nat) (full : Bool) : Int :=
  let a := if full then PermissionDiagonalProbe.exterior G j w+b₃ G j w else b₃ G j w
  (PermissionUniversalPathRead.padding a (b₅ G j) 0 : Int)*(2:Int)^(k₀ G j)

theorem collapsed_value {V : Type} [Fintype V] [DecidableEq V] (G : CNF V)
    (j w rank : Nat) (full : Bool) (nil : (2 : FinitePrecision.Word w)^(rank+1)=0) :
    (Int.cast (contraction (weightedNetwork G (mat^(j+1)) (padScale G j w full))) : FinitePrecision.Word w)=
      if full then PermissionDiagonalProbe.probe G j w else word G j w rank := by
  rw [weightedNetwork_value]
  cases full
  · simp only [Bool.false_eq_true, if_false]
    rw [PermissionDiagonalOriginal.physical]
    simp only [padScale, Bool.false_eq_true, if_false, mul_assoc]
  · rw [PermissionDiagonalProbe.physical G j w rank nil]
    simp only [padScale, if_true, mul_assoc]


/-- A general explicitly supplied clone need not have the frozen
intermediate word. Its own collapsed network and own measured header
nevertheless give the requested model count if cloning preserved it. -/
theorem collapsed_recovers {V : Type} [Fintype V] [DecidableEq V] (G : CNF V)
    (n w count : Nat) (full : Bool)
    (used : Function.Surjective (CNFCloning.owner G))
    (models : Fintype.card {x : V → Bool // Holds G x}=count)
    (bound : count≤2^n)
    (width : 8*PermissionDiagonalGeometry.mass_ G (n+1)<w) :
    let j := n+1
    let b := if full then PermissionDiagonalProbe.exterior G j w+b₃ G j w else b₃ G j w
    PermissionUniversalPathRead.read w (n+2) (k₀ G j) b (b₅ G j) 0
      (Fintype.card (Position G))
      (Int.cast (contraction (weightedNetwork G (mat^(j+1)) (padScale G j w full))) : FinitePrecision.Word w)
      =count := by
  let j := n+1
  let b := if full then PermissionDiagonalProbe.exterior G j w+b₃ G j w else b₃ G j w
  have paid := PermissionDiagonalOriginal.budget G j
  have pos : 0<PermissionDiagonalGeometry.mass_ G j := by
    unfold PermissionDiagonalGeometry.mass_ PermissionUniversalSchedule.mass
    positivity
  have hardCount : hard (formula G)=(count:Int) := by
    rw [PermissionUniversalFormula.models, models]
  have recover := PermissionUniversalPathRead.original (formula G) n j (k₀ G j) b (b₅ G j) 0
    (PermissionDiagonalGeometry.mass_ G j) w count
    (PermissionUniversalFormula.boolean_rows G used) hardCount bound (by dsimp [j]; omega)
    paid.1 paid.2 pos width
  simpa only [weightedNetwork_value,padScale,mul_assoc] using recover

#print axioms weightedNetwork_value
#print axioms collapsed_value
#print axioms collapsed_recovers
end Paper7.DiagonalCompose
