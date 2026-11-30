import T2ModeMachineOneCount
import NativeModeLeftSourceValue
import NativeModeRightSupportBridge
import NativeModeGroupFibreSum

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsActive NativeSourceCount
open scoped BigOperators

def sourceLeftWeight (a : Environment) (S : Finset (Incidence a.m.a.q))
    (g : Fin a.m.a.J) : Jet a.p (a.d+1) := by
  classical
  exact ∏ i ∈ blockSupport (Menu.leftOwner a.m.a) Finset.univ g,
    MainDifferences.diff (blockSupport owner S i)
      (fun T => trackJet a.p a.d (monomialCount (liftRow a.m.a.q i) T : Int))

def sourceRightWeight (a : Environment) (S : Finset (Incidence a.m.a.q))
    (g : Fin a.m.a.J) : Jet a.p (a.d+1) := by
  classical
  exact (2 : Jet a.p (a.d+1)) ^
      ((blockSupport (Menu.rightOwner a.m.a) Finset.univ g).card -
        (blockSupport (Menu.rightOwner a.m.a) (S.image variableEnd) g).card)

/-- The actual root, with the genuine per-group callbacks and no stipulated
factor identification, is the source sum on its exact incidence-degree fibre. -/
theorem actual_original_source_fibre (a : Environment) :
    (localJob a.graph a.localEval).original =
      ∑ S : sourceFibre a.m,
        (∏ g, sourceLeftWeight a S.val g) * (∏ g, sourceRightWeight a S.val g) := by
  refine actual_group_fibre_sum a (sourceLeftWeight a) (sourceRightWeight a) ?_ ?_
  · intro w g
    exact actual_left_source_value_fixed a w g
  · intro w g
    simpa only [Environment.dataValue, Fin.addCases_right, rightGroupJet, sourceRightWeight] using
      actual_right_data_block_factor a w g

theorem sourceWeight_ungrouped (a : Environment) (S : Finset (Incidence a.m.a.q)) :
    ((∏ g, sourceLeftWeight a S g) * (∏ g, sourceRightWeight a S g)) =
      MainDifferences.diff S (fun T => MvPolynomial.eval (MainDifferences.point T)
        (paritySystem (w:=a.p) (liftRow a.m.a.q) a.d)) *
      (2 : Jet a.p (a.d+1)) ^ (a.m.a.q.n - (S.image variableEnd).card) := by
  classical
  unfold sourceLeftWeight sourceRightWeight
  rw [grouped_product, ← test_product_local a.p a.d owner _ (source_own a.m.a.q) S]
  rw [grouped_variable_weight _ _ _ (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

theorem actual_original_source_fibre_ungrouped (a : Environment) :
    (localJob a.graph a.localEval).original =
      ∑ S : sourceFibre a.m,
        MainDifferences.diff S.val (fun T => MvPolynomial.eval (MainDifferences.point T)
          (paritySystem (w:=a.p) (liftRow a.m.a.q) a.d)) *
        (2 : Jet a.p (a.d+1)) ^ (a.m.a.q.n - (S.val.image variableEnd).card) := by
  rw [actual_original_source_fibre]
  apply Finset.sum_congr rfl
  intro S _
  exact sourceWeight_ungrouped a S.val

#print axioms sourceWeight_ungrouped
def sourceDegree (b : Menu.Base) (S : Finset (Incidence b.q)) (q : Menu.Slot b) : Nat :=
  (blockSupport (fun e : Incidence b.q =>
    (Menu.leftOwner b e.val.1, Menu.rightOwner b e.val.2)) S q).card

/-- The object-typed sum can be used as the exact subset filter at the
ordinary traversal interface; no existential correspondence is inserted. -/
theorem actual_original_source_filter (a : Environment) :
    (localJob a.graph a.localEval).original =
      ∑ S ∈ (Finset.univ : Finset (Finset (Incidence a.m.a.q))).filter
          (fun S => sourceDegree a.m.a S = a.m.d),
        MainDifferences.diff S (fun T => MvPolynomial.eval (MainDifferences.point T)
          (paritySystem (w:=a.p) (liftRow a.m.a.q) a.d)) *
        (2 : Jet a.p (a.d+1)) ^ (a.m.a.q.n - (S.image variableEnd).card) := by
  classical
  rw [actual_original_source_fibre_ungrouped]
  symm
  apply Finset.sum_subtype
  intro S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h q => congrFun h q, fun h => funext h⟩

#print axioms actual_original_source_filter

#print axioms actual_original_source_fibre_ungrouped

#print axioms actual_original_source_fibre
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata


set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.T2ModeMachine
open Paper7 NativeDfsControl.Files NativeDfsActive
open NativeDfsActive.History (maximum declarationSize)
open PermissionCoordinateInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeBucket.Width.NativeModeMetadata NativeSourceCount
open scoped BigOperators

/-- A fixed ordinary native subroutine produces, in the same charged run,
the full Jet of the exact original incidence degree fibre. Applies to the
positive-wire unpadded mode and the measured source syntax in the sender. -/
theorem frozen_one_mode_source_filter (c : Nat) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e K B b C d : Nat,
      ∀ (a : ActiveMode c) (k L : Nat), SourceSyntax a.a k L →
      let P := A*(a.a.graph.E+a.a.graph.ell+declarationSize a.a.graph+1)^e
      let U := B*(NativeVertexCall.inputCap a.a.graph+1)^b
      let G := C*(a.a.five_source.length+1)^d
      let y := ∑ S ∈ (Finset.univ : Finset (Finset (Incidence a.a.m.a.q))).filter
          (fun S => sourceDegree a.a.m.a S = a.a.m.d),
        MainDifferences.diff S (fun T => MvPolynomial.eval (MainDifferences.point T)
          (paritySystem (w:=a.a.p) (liftRow a.a.m.a.q) a.a.d)) *
        (2 : Jet a.a.p (a.a.d+1)) ^ (a.a.m.a.q.n - (S.image variableEnd).card)
      ∃ t : Nat,
        (t : ℝ) ≤ G+1+(P : ℝ)*(((2^(L*k)+1)*U : Nat)+1 : ℝ)*
          (2 : ℝ)^((K : ℝ)*CircuitBlocks.fee a.a.graph.E (maximum a.a.graph)) ∧
        NativeDfsControl.FileCall.Returns Z o (Fields.word a.a.five_source)
          (Fields.word (words a.a.graph.p a.a.graph.ell
            (finiteReads a.a.graph.p a.a.graph.ell y))) t
          (max G (P+4096*U)) := by
  obtain ⟨Z,o,A,e,K,B,b,C,d,run⟩ := frozen_one_mode_native_mask c
  refine ⟨Z,o,A,e,K,B,b,C,d,?_⟩
  intro a k L h
  have r := run a k L h
  dsimp only at r ⊢
  rw [← native_mask_value_sum a.a, actual_original_source_filter a.a] at r
  exact r

#print axioms frozen_one_mode_source_filter
end SharpETH.Compact.T2ModeMachine
