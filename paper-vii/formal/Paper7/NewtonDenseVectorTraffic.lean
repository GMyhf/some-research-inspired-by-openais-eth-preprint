import Paper7.NewtonDenseRadix

/-! Directly indexed vectors in the dense Newton passes. The counters follow
the recursive visits and the materialization of each next row. Each reference
slot read/write or successor/address addition acts on one bounded address
word. -/

namespace Paper7.DenseNewton.Traffic

def tensor : List ℕ → ℕ
  | [] => 1
  | n::ns => 1+n*(8+tensor ns)

def triangle (ns : List ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => triangle ns n+4*(n+1)+n*(tensor ns+9)+2

def transform : List ℕ → ℕ
  | [] => 1
  | n::ns => 2+5*n+n*transform ns+triangle ns n

def Positive (ns : List ℕ) : Prop := ∀ n∈ns,0<n

theorem tail_positive (h : Positive (n::ns)) : Positive ns := fun j hj => h j (by simp [hj])

theorem product_positive {ns : List ℕ} (h : Positive ns) : 0<ns.prod := by
  induction ns with
  | nil => decide
  | cons n ns ih => exact Nat.mul_pos (h n (by simp)) (ih (tail_positive h))

theorem tensor_bound (ns : List ℕ) (h : Positive ns) :
    tensor ns ≤ 10*(ns.length+1)*ns.prod := by
  induction ns with
  | nil => simp [tensor]
  | cons n ns ih =>
    have th := tail_positive h
    have hn := h n (by simp)
    have hv := product_positive th
    have smaller := Nat.mul_le_mul_left n (ih th)
    simp only [tensor,List.length_cons,List.prod_cons]
    calc
      _ ≤ 1+8*n+n*(10*(ns.length+1)*ns.prod) := by rw [Nat.mul_add]; omega
      _ ≤ _ := by
        obtain ⟨u,eu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
        rw [eu]
        obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        simp only [Nat.succ_eq_add_one]
        ring_nf
        omega

theorem triangle_bound (ns : List ℕ) (n : ℕ) :
    triangle ns n ≤ 1+n*(n+1)*(tensor ns+15) := by
  induction n with
  | zero => simp [triangle]
  | succ n ih => simp only [triangle]; nlinarith

theorem transform_bound (ns : List ℕ) (h : Positive ns) :
    transform ns ≤ 100*(ns.length+1)*ns.prod*(ns.sum+1) := by
  induction ns with
  | nil => simp [transform]
  | cons n ns ih =>
    have th := tail_positive h
    have hn := h n (by simp)
    have hv := product_positive th
    have tc := triangle_bound ns n
    have routes := tensor_bound ns th
    have part := Nat.mul_le_mul_left n (ih th)
    have tri := Nat.mul_le_mul_left (n*(n+1)) (Nat.add_le_add_right routes 15)
    simp only [transform,List.length_cons,List.prod_cons,List.sum_cons]
    calc
      _ ≤ 2+5*n+n*(100*(ns.length+1)*ns.prod*(ns.sum+1))+
          (1+n*(n+1)*(10*(ns.length+1)*ns.prod+15)) := by omega
      _ ≤ _ := by
        obtain ⟨u,eu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
        rw [eu]
        obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        simp only [Nat.succ_eq_add_one]
        ring_nf
        omega

def sampleRefs : (ns : List ℕ) → (Point ns → Work R) → Work (Table R ns)
  | [],f => f ()
  | n::ns, f =>
    let v := Work.collect (fun j => sampleRefs ns (fun i => f (j,i)))
    ⟨v.value,1+8*n+v.operations⟩

theorem sample_semantics (ns : List ℕ) (f : Point ns → Work R) (i : Point ns) :
    entry ns (sampleRefs ns f).value i=(f i).value := by
  induction ns with
  | nil => cases i; rfl
  | cons n ns ih =>
    change entry ns (Work.collect _).value[i.1] i.2 = _
    rw [Work.collect_get]
    exact ih _ _

theorem sample_reference_cost (ns : List ℕ) (f : Point ns → Work R) (single : ∀ i, (f i).operations=1) :
    (sampleRefs ns f).operations=tensor ns := by
  induction ns with
  | nil => exact single ()
  | cons n ns ih =>
    simp only [sampleRefs,Work.collect_operations,tensor]
    have same (j : Fin n) := ih (fun i => f (j,i)) (fun i => single (j,i))
    simp [same]; ring

end Paper7.DenseNewton.Traffic
#print axioms Paper7.DenseNewton.Traffic.transform_bound
#print axioms Paper7.DenseNewton.Traffic.sample_semantics
#print axioms Paper7.DenseNewton.Traffic.sample_reference_cost
