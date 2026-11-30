import Paper7.NormalBarrierWholeCut

/-! At low precision the actual scalar on any one cut has an expansion
indexed by subsets of the original undirected edges. Terms above the
precision vanish after reduction, even when an arbitrary common
denominator shift is present. -/

noncomputable section
namespace Paper7.NormalBarrier.IPPrecision
open scoped Matrix BigOperators
open DNNF Crossing Fourier QuadraticVerifier Filtered
variable {V:Type} [LinearOrder V] [Fintype V]

def edgeCode (G:Graph V) (S:Finset V) (x:Cube S) : Cube ↥(graphEdges G) :=
  fun e => edgeSide S (asBool x) e.val

theorem edge_dot (G:Graph V) (S:Finset V) (x:Cube S) (y:Cube ↥(Sᶜ:Finset V)) :
    quadratic G (asBool ((split S).symm (x,y)))=Fourier.dot (edgeCode G S x) (edgeCode G Sᶜ y) := by
  let z := (split S).symm (x,y)
  have ids := (split S).apply_symm_apply (x,y)
  have l : (fun a:S => asBool z a.val)=asBool x := congrArg asBool (congrArg Prod.fst ids)
  have r : (fun a:↥(Sᶜ:Finset V) => asBool z a.val)=asBool y := congrArg asBool (congrArg Prod.snd ids)
  have h := factored_hits G S (asBool z)
  rw [l,r] at h
  have eq : (∑e:↥(graphEdges G),edgeSide S (asBool x) e.val*edgeSide Sᶜ (asBool y) e.val)=hits G (asBool z) :=
    (Finset.sum_coe_sort (graphEdges G) (fun e => edgeSide S (asBool x) e*edgeSide Sᶜ (asBool y) e)).trans h
  rw [←cast_hits]
  dsimp only [Fourier.dot,edgeCode]
  have lift := congrArg (fun n:ℕ => (n:F)) eq.symm
  simpa only [Nat.cast_sum,Nat.cast_mul] using lift

theorem edge_table (G:Graph V) (S:Finset V) (p g:ℕ) :
    fullTable G S p g=(table (I := ↥(graphEdges G)) p g).submatrix
      (fun x => index (edgeCode G S x)) (fun y => index (edgeCode G Sᶜ y)) := by
  ext x y
  rw [fullTable,Matrix.of_apply,edge_dot]; exact scaled_dot p g _ _

theorem edge_upper (G:Graph V) (S:Finset V) (p g:ℕ) (hp:0<p) :
    Factors (fullTable G S p g) (budget (graphEdges G).card p) := by
  rw [edge_table]
  apply factor_pull
  simpa only [Fintype.card_coe] using (least_binomial (I := ↥(graphEdges G)) p g hp).1

def subsetTest {I:Type*} [Fintype I] [DecidableEq I] {R:Type*} [CommRing R] (x:Cube I) (u:Finset I) : R :=
  if u⊆support x then 1 else 0

theorem test_monomial {I:Type*} [Fintype I] [DecidableEq I] {R:Type*} [CommRing R] (x:Cube I) (u:Finset I) :
    subsetTest x u=∏i∈u,((canon (x i):ℤ):R) := by
  by_cases h:u⊆support x
  · rw [subsetTest,if_pos h]
    apply (Finset.prod_eq_one _).symm
    intro i hi
    have ne := (Finset.mem_filter.mp (h hi)).2
    simp [canon,ne]
  · obtain ⟨i,hi,no⟩ := Finset.not_subset.mp h
    have zero : x i=0 := by simpa [support] using no
    rw [subsetTest,if_neg h]
    exact (Finset.prod_eq_zero hi (by simp [canon,zero])).symm

theorem truncated_edges (G:Graph V) (S:Finset V) (p g:ℕ) (x:Cube S) (y:Cube ↥(Sᶜ:Finset V)) :
    fullTable G S p g x y=
      ∑i∈Finset.univ.filter (fun i:Dim ↥(graphEdges G) => (subset i).Nonempty ∧ (subset i).card≤p),
        (subsetTest (edgeCode G S x) (subset i):ZMod (2^(p+g)))*slot p g i*subsetTest (edgeCode G Sᶜ y) (subset i) := by
  let L := edgeCode G S x
  let B := edgeCode G Sᶜ y
  rw [edge_table,Matrix.submatrix_apply,zeta_form,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,zeta,Matrix.of_apply,index,subset,Equiv.symm_apply_apply]
  change (∑i,subsetTest L (subset i)*slot p g i*subsetTest B (subset i))=_
  apply (Finset.sum_subset (Finset.filter_subset ..) _).symm
  intro i _ no
  have vanish : slot p g i=0 := by
    apply not_ne_iff.mp
    exact fun nz => no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(slot_visible p g i).mp nz⟩)
  rw [vanish,mul_zero,zero_mul]

end Paper7.NormalBarrier.IPPrecision

#print axioms Paper7.NormalBarrier.IPPrecision.truncated_edges
