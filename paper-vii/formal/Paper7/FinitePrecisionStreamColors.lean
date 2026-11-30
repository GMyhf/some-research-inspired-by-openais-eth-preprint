import Paper7.FinitePrecisionPublicFile
import Paper7.FinitePrecisionStreamWeighted
import Paper7.ColorNumerical

/-! Both original colored-table interfaces: the common symbolic file
has independent named marker coordinates; the numerical file has no
markers and its ordinary model count is the original contraction. -/

namespace Paper7.SerializedColors

open ColorCNF ColorFlags ColorPrefix DefinitionalCNF BitStream IndexedCNF
open scoped BigOperators Classical

variable {E V:Type} [Fintype E] [Fintype V] {q b m:ℕ}
 (d:V→ℕ) (port:∀v,Fin (d v)→E) (color:Fin q→Word b)
 (names:Vars d port color≃Fin m)

noncomputable def symbolic := PublicFile.encode names (ColorCNF.formula d port color)

theorem symbolic_file (hc:Function.Injective color) {R:Type*} [CommSemiring R] (X:Raw d q→R) :
    let F:=ColorCNF.formula d port color
    let z:=PublicFile.instanceOf names F
    finiteFile.parse (symbolic d port color names)=some (z,[]) ∧
    (symbolic d port color names).length≤2*addressWidth (m+1)+2+(3*addressWidth m+8)*F.length ∧
    (∑y:{y:Fin m→Bool // Holds z.2 y},∏j,literalWeights d port color X (names.symm j) (y.val j))=
      ∑α:E→Fin q,∏v,X ⟨v,fun i=>α (port v i)⟩ := by
  dsimp only
  refine ⟨PublicFile.parse ..,PublicFile.correct_size names _ (formula_size d port color).2,?_⟩
  rw [PublicFile.weighted]
  convert weighted_polynomial d port color hc X using 1
  apply Finset.sum_congr
  · ext x; simp
  · intro x _; rfl

noncomputable def numerical (B:ℕ) (X:Raw d q→ℕ) := SerializedWeights.code (fun _:Fin m=>B)
  (fun j b=>literalWeights d port color X (names.symm j) b) (rename names (ColorCNF.formula d port color))

set_option maxHeartbeats 1600000 in
theorem numerical_file (hc:Function.Injective color) (B:ℕ) (hB:0<B) (X:Raw d q→ℕ) (fit:∀t,X t<2^B) :
    let F:=ColorCNF.formula d port color
    let N:=5*(F.map List.length).sum+3*F.length+46*(m*B)+14*m+4
    let bytes:=numerical d port color names B X
    ∃z:IndexedCNF.Instance,IndexedCNF.file.parse bytes=some (z,[]) ∧
      bytes.length≤IndexedCNF.bound (m+m*B) N (3*N+1) ∧
      Nat.card {y:Fin z.1⊕Fin z.2.1→Bool // Holds z.2.2 y}=
        ∑α:E→Fin q,∏v,X ⟨v,fun i=>α (port v i)⟩ := by
  let F:=ColorCNF.formula d port color
  let w:=fun _:Fin m=>B
  let u:Fin m→Bool→ℕ:=fun j b=>literalWeights d port color X (names.symm j) b
  have h:=SerializedWeights.binary_reduction w u (rename names F)
    (fun i z=>numerical_weights d port color B hB X fit _ z)
  dsimp only at h ⊢
  refine ⟨_,h.1,?_,h.2.2.trans ?_⟩
  · simpa only [numerical,SerializedWeights.budget,w,F,CNFRenumber.literals,CNFRenumber.clauses,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h.2.1
  · exact (symbolic_file d port color names hc X).2.2

#print axioms symbolic_file
#print axioms numerical_file

end Paper7.SerializedColors
