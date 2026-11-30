import MeasuredInverseOrdinal

namespace Paper7.DiagonalCompose.MeasuredEdges.Inverse
open NativeDfsControl NativeDfsControl.Files PermissionDiagonalOrder
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def source (a : Locate) : Word := saved a 0 []

noncomputable def finish (a : Locate) : Word :=
  saved a (target a).1.val (tally (target a).2.val)

noncomputable def trajectory (a : Locate) (j : Nat) : Word :=
  if j ≤ (target a).1.val then saved a j [] else finish a

theorem saved_length (a : Locate) (j : Nat) (s : Word) :
    (saved a j s).length = 2*(2*a.1.toSigned.raw.length+a.2.val+1)+2*j+s.length+2 := by
  simp only [saved,NativeDfsExtension.Leaf.Product.pair_size,tally,List.length_replicate]
  omega

theorem layout_bound (a : Locate) (j : Nat) :
    (trajectory a j).length ≤ (finish a).length := by
  unfold trajectory
  split
  · rename_i le
    simp only [saved_length,finish,tally,List.length_replicate,List.length_nil]
    omega
  · rfl

theorem native :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ B b C e : Nat, ∀ a : Locate,
      let L := (finish a).length
      let T := B*(L+2)^b
      let P := C*(L+1)^e
      ∃ t ≤ P+((target a).1.val+1)*(116*(L+1)+28*T), FileCall.Returns Z o
        (Fields.word (source a)) (Fields.word (finish a)) t (P+16*T) := by
  obtain ⟨D,d,B,b,one⟩ := printer.returns
  obtain ⟨Z,o,C,e,runs⟩ := Exchange.Controller.bounded D d
  refine ⟨Z,o,B,b,C,e,?_⟩
  intro a
  let L := (finish a).length
  let T := B*(L+2)^b
  let c := (target a).1.val
  have h := runs (c+1) (trajectory a) L T T (by omega) (fun j _ => layout_bound a j)
  have startEq : trajectory a 0 = source a := by simp [trajectory,source]
  have stopEq : trajectory a (c+1) = finish a := by
    have no : ¬ c+1 ≤ (target a).1.val := by change ¬ c+1 ≤ c; omega
    simp [trajectory,no]
  rw [startEq,stopEq] at h
  apply h
  intro j hj
  have le : j ≤ c := by omega
  let t : Visit := ⟨a,⟨⟨j, lt_of_le_of_lt le (target a).1.isLt⟩,le⟩⟩
  obtain ⟨u,hu,go⟩ := one t
  have prev : trajectory a j = saved a j [] := by simp [trajectory,show j ≤ (target a).1.val from le]
  have cap : (false :: saved a j []).length+1 ≤ L+2 := by
    have size := layout_bound a j
    rw [prev] at size
    simpa only [List.length_cons,Nat.add_assoc] using Nat.add_le_add_right size 2
  have clock : u ≤ T := hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _))
  refine ⟨u,clock,space_mono ?_ clock⟩
  rw [prev]
  by_cases fin : j=c
  · have last : j+1=c+1 := by omega
    have after : trajectory a (j+1)=finish a := by rw [last]; exact stopEq
    have slot : a.2.val-total (a.1.cnf.take (target a).1.val)=(target a).2.val := by
      have eq := target_index a
      omega
    rw [after]
    simpa [t, c, fin, finish, slot] using go
  · have next : j+1≤c := by omega
    have after : trajectory a (j+1)=saved a (j+1) [] := by
      simp [trajectory,show j+1 ≤ (target a).1.val from next]
    have notLast : j+1≠c+1 := by omega
    simpa [t, c, fin, notLast, after] using go

#print axioms saved_length
#print axioms native
end Paper7.DiagonalCompose.MeasuredEdges.Inverse
