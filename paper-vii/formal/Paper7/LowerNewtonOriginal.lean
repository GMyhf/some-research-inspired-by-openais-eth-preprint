import Paper7.LowerNewtonSubstitution

/-! The common Pascal/forward-substitution kernel used by P3 and P4.
One call acquires all the outputs at the same node. Every word arithmetic
operation of the two shared table passes is counted. -/

namespace Paper7.LowerNewton

open Paper7.DenseNewton
open scoped BigOperators

def basis (R : Type*) [CommSemiring R] (x y : Node r D) : R :=
  ∏ t, ((x t).val.choose (y t).val : R)

def Ordered (nodes : Vector (Node r D) K) : Prop :=
  ∀ i j : Fin K, (∀ t, nodes[i] t ≤ nodes[j] t) → i ≤ j

def atNode (nodes : Vector (Node r D) K) (i : ℕ) : Node r D :=
  if h : i<K then nodes[i] else fun _ => 0

theorem higher_zero [CommSemiring R] (nodes : Vector (Node r D) K) (h : Ordered nodes)
    (i j : Fin K) (up : i<j) : basis R nodes[i] nodes[j]=0 := by
  classical
  obtain ⟨t, bad⟩ : ∃ t, nodes[i] t < nodes[j] t := by
    by_contra! no
    exact (not_le_of_gt up) (h j i no)
  have vanishes : (nodes[i] t).val.choose (nodes[j] t).val = 0 := Nat.choose_eq_zero_of_lt bad
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  change (((nodes[i] t).val.choose (nodes[j] t).val : ℕ) : R)=0
  rw [vanishes, Nat.cast_zero]

structure Result (R : Type*) (K m : ℕ) where
  output : Vector (Vector R m) K
  acquisitions : ℕ
  pascalAdditions : ℕ
  substitutionOps : ℕ

def run [CommRing R] (nodes : Vector (Node r D) K) (source : Node r D → Vector R m) : Result R K m :=
  let input := Work.collect (fun i : Fin K => (⟨source nodes[i], 1⟩ : Work (Vector R m)))
  let p := pascal D D
  let A := fun i j => weight p (atNode nodes i) (atNode nodes j)
  let result := solve A (getRow input.value) K
  ⟨result.value, input.operations, p.additions, result.operations⟩

theorem original_cost [CommRing R] (nodes : Vector (Node r D) K) (source : Node r D → Vector R m) :
    let x := run nodes source
    x.acquisitions=K ∧ x.pascalAdditions=D*D ∧ x.substitutionOps=K.choose 2*(r+2*m) := by
  dsimp only [run]
  refine ⟨by simp, pascal_cost .., solve_cost _ _ K r ?_⟩
  intro i _ j _
  exact gather_cost .. 

theorem original [CommRing R] (nodes : Vector (Node r D) K) (order : Ordered nodes)
    (source : Node r D → Vector R m) (c : ℕ → Fin m → R)
    (expansion : ∀ i : Fin K, ∀ t : Fin m,
      (source nodes[i])[t] = ∑ j : Fin K, basis R nodes[i] nodes[j]*c j.val t)
    (i : Fin K) (t : Fin m) : (run nodes source).output[i][t]=c i.val t := by
  let input := Work.collect (fun i : Fin K => (⟨source nodes[i], 1⟩ : Work (Vector R m)))
  let A := fun i j => weight (pascal D D : Pascal R D D) (atNode nodes i) (atNode nodes j)
  have value (i j : Fin K) : (A i.val j.val).value=basis R nodes[i] nodes[j] := by
    simpa only [A, atNode, dif_pos i.isLt, dif_pos j.isLt, basis] using
      weight_value (R:=R) r D (nodes[i]) (nodes[j])
  apply solve_value A (getRow input.value) c K _ i t
  intro k hk b
  let u : Fin K := ⟨k,hk⟩
  have diagonal : (A k k).value=1 := by simpa only [basis, Nat.choose_self, Nat.cast_one, Finset.prod_const_one] using value u u
  let f (j : ℕ) := (A k j).value*c j b
  have full : (source nodes[u])[b]=∑ j ∈ Finset.range K, f j := by
    rw [expansion, ←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [show f j.val=(A u.val j.val).value*c j.val b from rfl, value]
  have drop : (∑ j ∈ Finset.range (k+1), f j) = ∑ j ∈ Finset.range K, f j := by
    apply Finset.sum_subset (Finset.range_mono hk)
    intro j hj lost
    let v : Fin K := ⟨j,Finset.mem_range.mp hj⟩
    have up : u<v := by change k<j; simp only [Finset.mem_range] at lost; omega
    rw [show f j=(A u.val v.val).value*c j b from rfl, value, higher_zero nodes order _ _ up, zero_mul]
  rw [←drop, Finset.sum_range_succ, show f k= c k b by simp [f,diagonal], add_comm] at full
  simpa [getRow, hk, input, Work.collect, u, f] using full

end Paper7.LowerNewton

#print axioms Paper7.LowerNewton.original
#print axioms Paper7.LowerNewton.original_cost
