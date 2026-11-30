import Paper7.OrdinaryMenuPaddedScopeDegree
import Paper7.AlgebraNativeSignClauses
import Paper7.MainUniformIncidenceValue
import Paper7.MainCNFFactors

/-! Numbered occurrence fibers and Boolean assignments in the actual
MAIN incidence format. These generic identifications keep the original
physical numbering when specialized to the completed ordinary file. -/
noncomputable section
namespace Paper7.MainIncidenceSemantics
open DefinitionalCNF CNFCloning OrdinaryMenuCore.Padded
open MainUniform MainGroups
open scoped Classical BigOperators

variable {X : Type} {n m : ℕ} (F : CNF X)
  (inc : Fin n ≃ Position F) (names : Fin m ≃ X)

def fiber (f : Fin F.length) :
    {i : Fin n // (inc i).1=f} ≃ Fin F[f].length :=
  (inc.subtypeEquiv (fun _=>Iff.rfl)).trans (clauseFiber F f)

theorem position (f : Fin F.length) (i : {i : Fin n // (inc i).1=f}) :
    inc i.val=⟨f,fiber F inc f i⟩ :=
  (congrArg Subtype.val ((clauseFiber F f).left_inv ⟨inc i.val,i.property⟩)).symm

def assignments : Finset (Fin m) ≃ (X→Bool) :=
  MainCNF.assignments.trans (Equiv.arrowCongr names (Equiv.refl Bool))

theorem assignment_value (A : Finset (Fin m)) (v : X) :
    assignments names A v=decide (names.symm v∈A) := rfl

theorem clause_hits (sign : FixedClause.Signs F) (A : Finset (Fin m))
    (f : Fin F.length) :
    (∃i : {i : Fin n // (inc i).1=f},
      decide (names.symm (owner F (inc i.val))∈A)=sign (inc i.val)) ↔
    NativeSigns.satisfied F sign f
      (fun i=>assignments names A (owner F i.val))=true := by
  have translated :
      (∃i : {i : Fin n // (inc i).1=f},
        decide (names.symm (owner F (inc i.val))∈A)=sign (inc i.val)) ↔
      ∃j : Fin F[f].length,
        assignments names A (owner F ⟨f,j⟩)=sign ⟨f,j⟩ := by
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨fiber F inc f i,?_⟩
      change assignments names A (owner F (inc i.val))=sign (inc i.val) at hi
      simpa only [position] using hi
    · rintro ⟨j,hj⟩
      refine ⟨(fiber F inc f).symm j,?_⟩
      change assignments names A (owner F (inc ((fiber F inc f).symm j).val))=
        sign (inc ((fiber F inc f).symm j).val)
      simpa only [position,Equiv.apply_symm_apply] using hj
  rw [translated]
  simp only [NativeSigns.satisfied,List.any_eq_true,List.mem_ofFn]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,⟨j,rfl⟩,by simpa only [id_eq,decide_eq_true_eq] using hj⟩
  · rintro ⟨_,⟨j,rfl⟩,hj⟩
    exact ⟨j,by simpa only [id_eq,decide_eq_true_eq] using hj⟩

theorem unweighted_count {L : Type} [CommRing L]
    (s : MarkedIncidence.Source) (inputs : ℕ→L)
    (markers : ∀v b,s.primary inputs v b=1) :
    s.count inputs=(Fintype.card {A : Finset (Fin s.c.V) // s.holds A}:L) := by
  classical
  simp only [MarkedIncidence.Source.count,MainGroups.mark,markers,Finset.prod_const_one]
  rw [←Finset.sum_filter]
  simp [Fintype.card_subtype]

end Paper7.MainIncidenceSemantics
#print axioms Paper7.MainIncidenceSemantics.position
#print axioms Paper7.MainIncidenceSemantics.clause_hits
#print axioms Paper7.MainIncidenceSemantics.unweighted_count
