import Paper7.NormalBarrierDegreeQueries
import Paper7.AlgebraMaskTransform

/-! A degree violation has an explicit (d+1)-dimensional Boolean-face
parity witness. The verifier needs only the original function's values. -/

namespace Paper7.NormalBarrier.DegreeRecognition
open scoped BigOperators Matrix
open CapacityPatternsFinite
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev F := ZMod 2

theorem anf_matrix (f : Finset V→F) : anf f=MaskRank.zeta V *ᵥ f := by
  funext A
  simp only [Matrix.mulVec,dotProduct,MaskRank.zeta,ite_mul,one_mul,zero_mul,←Finset.sum_filter]
  have same:(Finset.univ.filter fun U : Finset V=>U⊆A)=A.powerset:=by ext U;simp
  rw [same]
  rfl

theorem involution (f : Finset V→F) : anf (anf f)=f := by
  rw [anf_matrix,anf_matrix,Matrix.mulVec_mulVec,MaskRank.zeta_sq,Matrix.one_mulVec]

def face (f : Finset V→F) (D X : Finset V) : F :=
  ∑T∈D.powerset,f (T∪(X\D))

theorem face_anf (c : Finset V→F) (D X : Finset V) :
    face (anf c) D X=restrictCoeff c D X D := by
  calc
    _ = anf (anf (restrictCoeff c D X)) D := by
      apply Finset.sum_congr rfl
      intro T hT
      exact (restricted_anf c D X T (Finset.mem_powerset.mp hT)).symm
    _ = _:=congrFun (involution _) D

theorem low_faces (c : Finset V→F) (d : ℕ) (low : degreeAtMost d c)
    (D X : Finset V) (size : d<D.card) : face (anf c) D X=0 := by
  rw [face_anf,restrictCoeff]
  apply Finset.sum_eq_zero
  intro T _
  by_cases full:T∩D=D
  · have sub:D⊆T:=Finset.inter_eq_right.mp full
    rw [if_pos full,low T (size.trans_le (Finset.card_le_card sub))]
  · rw [if_neg full]

theorem shifted (c : Finset V→F) (D X : Finset V) (sep : Disjoint X D) :
    face (anf c) D X=anf (fun U=>c (U∪D)) X := by
  rw [face_anf,restrictCoeff,←Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun T _=>T∪D)
  · intro T hT
    have sub: T⊆X:=Finset.mem_powerset.mp hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩
    · exact Finset.union_subset (sub.trans Finset.subset_union_right) Finset.subset_union_left
    · exact Finset.inter_eq_right.mpr Finset.subset_union_right
  · intro A hA B hB eq
    have a:Disjoint A D:=sep.mono_left (Finset.mem_powerset.mp hA)
    have b:Disjoint B D:=sep.mono_left (Finset.mem_powerset.mp hB)
    have diff:=congrArg (fun U : Finset V=>U\D) eq
    simpa [Finset.union_sdiff_distrib,Finset.sdiff_eq_self_of_disjoint a,
      Finset.sdiff_eq_self_of_disjoint b] using diff
  · intro T hT
    obtain ⟨inside,full⟩:=Finset.mem_filter.mp hT
    have contained:=Finset.mem_powerset.mp inside
    refine ⟨T\D,Finset.mem_powerset.mpr ?_,Finset.sdiff_union_of_subset (Finset.inter_eq_right.mp full)⟩
    intro i hi
    exact (Finset.mem_union.mp (contained (Finset.mem_sdiff.mp hi).1)).resolve_left (Finset.mem_sdiff.mp hi).2
  · intro T _;simp

theorem high_witness (c : Finset V→F) (d : ℕ) (high : ¬degreeAtMost d c) :
    ∃ D X : Finset V,D.card=d+1 ∧ Disjoint X D ∧ face (anf c) D X≠0 := by
  simp only [degreeAtMost,not_forall] at high
  obtain ⟨A,big,alive⟩:=high
  obtain ⟨D,sub,size⟩:=Finset.exists_subset_card_eq (show d+1≤A.card by omega)
  have coeff:(fun U : Finset V=>c (U∪D)) (A\D)≠0:=by
    simpa only [Finset.sdiff_union_of_subset sub] using alive
  have existsPoint:∃ X⊆A\D,anf (fun U=>c (U∪D)) X≠0:=by
    by_contra! zero
    exact coeff (anf_faithful (fun U=>c (U∪D)) (A\D) zero)
  obtain ⟨X,inX,nonzero⟩:=existsPoint
  have sep:Disjoint X D:=Finset.sdiff_disjoint.mono_left inX
  exact ⟨D,X,size,sep,(shifted c D X sep).trans_ne nonzero⟩

def lowDegree (d : ℕ) (f : Finset V→F) := degreeAtMost d (anf f)

theorem certificate (d : ℕ) (f : Finset V→F) :
    ¬lowDegree d f ↔ ∃D X : Finset V,D.card=d+1 ∧ Disjoint X D ∧ face f D X≠0 := by
  constructor
  · intro high
    simpa only [involution] using high_witness (anf f) d high
  · rintro ⟨D,X,size,_,nonzero⟩ low
    have zero:=low_faces (anf f) d low D X (by omega)
    rw [involution] at zero
    exact nonzero zero

def verify (d : ℕ) (f : Finset V→F) (D X : Finset V) : Bool :=
  decide (D.card=d+1 ∧ Disjoint X D ∧ face f D X≠0)

theorem verified (d : ℕ) (f : Finset V→F) :
    (∃D X,verify d f D X=true) ↔ ¬lowDegree d f := by
  simp only [verify,decide_eq_true_eq,certificate]

omit [Fintype V] [DecidableEq V] in
theorem value_calls (d : ℕ) (D : Finset V) (size : D.card=d+1) :
    D.powerset.card=2^(d+1) := by rw [Finset.card_powerset,size]

#print axioms certificate
#print axioms verified
#print axioms value_calls
end Paper7.NormalBarrier.DegreeRecognition
