import Paper7.RootedWalk
import Paper7.CircuitBundles

/-! Ordinary row dynamic programming is exactly the finite sum over
directed walks, with every arrival and every transition retained. -/

namespace Paper7.WalkPaths

open scoped BigOperators Classical

variable {V R : Type*} [Fintype V] [CommRing R]

def endpoint (root : V) : {k : ℕ} → (Fin k → V) → V
  | 0, _ => root
  | k+1, p => p (Fin.last k)

noncomputable def weight (A : V → V → R) (root : V) {k : ℕ} (p : Fin k → V) : R :=
  ∏ i : Fin k, A (Fin.cons (α:=fun _ => V) root p i.castSucc) (p i)

omit [Fintype V] in
theorem weight_snoc (A : V → V → R) (root : V) {k : ℕ} (p : Fin k → V) (v : V) :
    weight A root (Fin.snoc p v)=weight A root p*A (endpoint root p) v := by
  rw [weight,Fin.prod_univ_castSucc]
  have hinit (i : Fin k) : Fin.cons (α:=fun _ => V) root (Fin.snoc p v) i.castSucc.castSucc=
      Fin.cons (α:=fun _ => V) root p i.castSucc := by
    rw [Fin.cons_snoc_eq_snoc_cons,Fin.snoc_castSucc]
  have hlast : Fin.cons (α:=fun _ => V) root (Fin.snoc p v) (Fin.last k).castSucc=endpoint root p := by
    rw [Fin.cons_snoc_eq_snoc_cons,Fin.snoc_castSucc]
    cases k
    · rfl
    · rw [Fin.cons_last]; rfl
  simp only [hinit,Fin.snoc_castSucc,Fin.snoc_last,hlast]
  rfl

noncomputable def row (A : V → V → R) (root : V) : ℕ → V → R
  | 0 => fun v => if v=root then 1 else 0
  | k+1 => fun v => ∑ u, row A root k u*A u v

theorem paths (A : V → V → R) (root : V) (k : ℕ) (v : V) :
    row A root k v=∑ p : Fin k → V, if endpoint root p=v then weight A root p else 0 := by
  induction k generalizing v with
  | zero => simp [row,endpoint,weight,eq_comm]
  | succ k ih =>
    rw [row]
    simp_rw [ih,Finset.sum_mul]
    rw [Finset.sum_comm]
    have hs : (∑ p : Fin (k+1) → V, if endpoint root p=v then weight A root p else 0)=
      ∑ z : V × (Fin k → V), if z.1=v then weight A root z.2*A (endpoint root z.2) z.1 else 0 := by
      rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k+1) => V))
        (fun p => if endpoint root p=v then weight A root p else 0)]
      apply Finset.sum_congr rfl
      intro z _
      have he : (Fin.snocEquiv (fun _ : Fin (k+1) => V)) z=Fin.snoc z.2 z.1 := rfl
      rw [he]
      have hend : endpoint root (Fin.snoc z.2 z.1)=z.1 := by simp [endpoint]
      rw [hend]
      rw [weight_snoc]
    rw [hs]
    conv_rhs => rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    simp [ite_mul]

#print axioms weight_snoc
#print axioms paths

end Paper7.WalkPaths
