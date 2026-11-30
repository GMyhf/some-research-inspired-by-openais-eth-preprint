import Paper7.NewtonDenseVectorTraffic

/-! Pointer-slot accounting for the exact measured difference result. The
primitives take indexed child entries, produce the next flattened vector of
references, and retain the first reference of every difference row. -/

namespace Paper7.DenseNewton.Traffic

private theorem collect_cost (f : Fin n → Work α) (c : ℕ) (h : ∀ i,(f i).operations=c) :
    (Work.collect f).operations=n*c := by
  rw [Work.collect_operations]
  calc
    _ = ∑ _i : Fin n, c := Finset.sum_congr rfl (fun i _ => h i)
    _ = _ := by simp

def subRefs [Sub R] : (ns : List ℕ) → Table R ns → Table R ns → Work (Table R ns)
  | [],a,b => ⟨(show R from a)-(show R from b),1⟩
  | n::ns,a,b =>
    let row := Work.collect fun i : Fin n => subRefs ns ((show Vector _ n from a)[i]) ((show Vector _ n from b)[i])
    ⟨row.value,1+8*n+row.operations⟩

theorem sub_vector [Sub R] (ns : List ℕ) (a b : Table R ns) :
    (subRefs ns a b).value=(subtract ns a b).value ∧ (subRefs ns a b).operations=tensor ns := by
  induction ns with
  | nil => exact ⟨rfl,rfl⟩
  | cons n ns ih =>
    have child (i : Fin n) := ih ((show Vector (Table R ns) n from a)[i]) ((show Vector (Table R ns) n from b)[i])
    constructor
    · apply Vector.ext
      intro i hi
      simpa [subRefs,subtract,Work.collect] using (child ⟨i,hi⟩).1
    · change 1+8*n+(Work.collect (fun i : Fin n => subRefs ns a[i] b[i])).operations=_
      rw [collect_cost _ (tensor ns) (fun i => (child i).2)]
      simp [tensor]; ring

def triangleRefs [Sub R] (ns : List ℕ) :
    (n : ℕ) → Vector (Table R ns) n → Work (Vector (Table R ns) n)
  | 0,_ => ⟨#v[],1⟩
  | n+1,v =>
    let next := Work.collect fun i : Fin n => subRefs ns v[i.succ] v[i.castSucc]
    let rest := triangleRefs ns n next.value
    ⟨Vector.ofFn (Fin.cases v[0] fun j => rest.value[j]),
      rest.operations+4*(n+1)+next.operations+9*n+2⟩

theorem triangle_vector [Sub R] (ns : List ℕ) (n : ℕ) (v : Vector (Table R ns) n) :
    (triangleRefs ns n v).value=(DenseNewton.triangle ns n v).value ∧
      (triangleRefs ns n v).operations=triangle ns n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    let next := Work.collect fun i : Fin n => subRefs ns v[i.succ] v[i.castSucc]
    let old := Work.collect fun i : Fin n => subtract ns v[i.succ] v[i.castSucc]
    have equal : next.value=old.value := by
      apply Vector.ext
      intro i hi
      simpa [next,old,Work.collect] using (sub_vector ns v[(⟨i,hi⟩ : Fin n).succ] v[(⟨i,hi⟩ : Fin n).castSucc]).1
    have h := ih next.value
    have hh := h.1.trans (congrArg (fun w => (DenseNewton.triangle ns n w).value) equal)
    constructor
    · exact congrArg (fun (w : Vector (Table R ns) n) => Vector.ofFn (Fin.cases v[0] (fun i => w[i]))) hh
    · change (triangleRefs ns n next.value).operations+4*(n+1)+next.operations+9*n+2=_
      rw [h.2]
      have cost : next.operations=n*tensor ns := collect_cost _ _ fun i => (sub_vector ns v[i.succ] v[i.castSucc]).2
      rw [cost,triangle]
      ring

def transformRefs [Sub R] : (ns : List ℕ) → Table R ns → Work (Table R ns)
  | [],a => ⟨a,1⟩
  | n::ns,a =>
    let branches := Work.collect fun i : Fin n => transformRefs ns ((show Vector _ n from a)[i])
    let final := triangleRefs ns n branches.value
    ⟨final.value,2+5*n+branches.operations+final.operations⟩

theorem transform_vector [Sub R] (ns : List ℕ) (v : Table R ns) :
    (transformRefs ns v).value=(DenseNewton.transform ns v).value ∧
      (transformRefs ns v).operations=transform ns := by
  induction ns with
  | nil => exact ⟨rfl,rfl⟩
  | cons n ns ih =>
    let entries : Vector (Table R ns) n := v
    let a := Work.collect fun i : Fin n => transformRefs ns entries[i]
    let b := Work.collect fun i : Fin n => DenseNewton.transform ns entries[i]
    have eq : a.value=b.value := by
      apply Vector.ext
      intro i hi
      simpa [a,b,Work.collect] using (ih entries[i]).1
    constructor
    · exact (triangle_vector ns n a.value).1.trans (congrArg (fun w => (DenseNewton.triangle ns n w).value) eq)
    · change 2+5*n+a.operations+(triangleRefs ns n a.value).operations=_
      rw [(triangle_vector ns n a.value).2]
      have cost : a.operations=n*transform ns := collect_cost _ _ fun i => (ih entries[i]).2
      rw [cost,transform]

end Paper7.DenseNewton.Traffic
#print axioms Paper7.DenseNewton.Traffic.transform_vector
#print axioms Paper7.DenseNewton.Traffic.triangle_vector
