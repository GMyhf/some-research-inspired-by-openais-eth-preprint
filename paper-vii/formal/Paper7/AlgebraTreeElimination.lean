import Paper7.AlgebraTreeEliminationOps

/-! Row elimination in the fraction field with a basis of data-dependent size. -/

namespace Paper7.TreeDescent.Elimination

open scoped BigOperators
open Computation

structure Frame (K : Type*) (w m : ℕ) where
  rank : ℕ
  vector : Fin rank → Fin w → K
  coeff : Fin m → Fin rank → K

def Frame.empty (K : Type*) (w m : ℕ) : Frame K w m := ⟨0, Fin.elim0, fun _ => Fin.elim0⟩

def Frame.skip {K : Type*} [Zero K] {w m : ℕ} (g : Frame K w m) : Frame K (w+1) m :=
  ⟨g.rank, fun j => Fin.cons 0 (g.vector j), g.coeff⟩

def Frame.addPivot {K : Type*} [Zero K] {w m : ℕ} (g : Frame K w m)
    (v : Fin (w+1) → K) (q : Fin m → K) : Frame K (w+1) m :=
  ⟨g.rank+1, Fin.cons v (fun j => Fin.cons 0 (g.vector j)), fun i => Fin.cons (q i) (g.coeff i)⟩

def ratios {K : Type*} [Field K] {w m : ℕ} (v : Fin m → Fin (w+1) → K) (p : Fin m) :=
  table fun i => primitive (v i 0 / v p 0)

def cleared {K : Type*} [Field K] {w m : ℕ} (v : Fin m → Fin (w+1) → K)
    (p : Fin m) (q : Fin m → K) :=
  table fun i => table fun j : Fin w =>
    (primitive (q i * v p j.succ)).bind fun t => primitive (v i j.succ - t)

@[simp] theorem ratios_steps {K : Type*} [Field K] {w m : ℕ}
    (v : Fin m → Fin (w+1) → K) (p : Fin m) : (ratios v p).steps = m := by
  simp [ratios,table,primitive]

@[simp] theorem cleared_steps {K : Type*} [Field K] {w m : ℕ}
    (v : Fin m → Fin (w+1) → K) (p : Fin m) (q : Fin m → K) :
    (cleared v p q).steps = m * (w * 2) := by
  simp [cleared,table,Computation.bind,primitive]

variable (O K : Type*) [CommRing O] [IsDomain O] [ValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]

noncomputable def eliminate : (w m : ℕ) → (Fin m → Fin w → K) → Computation (Frame K w m)
  | 0, m, _ => pure (Frame.empty K 0 m)
  | w+1, 0, _ => pure (Frame.empty K (w+1) 0)
  | w+1, m+1, v =>
      (pivot O K m (fun i => v i 0)).bind fun p =>
        (lesser O K (v p 0) 0).bind fun zero =>
          if zero then (eliminate w (m+1) (fun i j => v i j.succ)).map Frame.skip
          else (ratios v p).bind fun q => (cleared v p q).bind fun t =>
            (eliminate w (m+1) t).map (fun g => g.addPivot (v p) q)

/-- One comparison per pivot candidate including the zero test, followed only on
nonzero pivot rows by one division per column and two field operations per tail entry. -/
theorem elimination_steps (w m : ℕ) (v : Fin m → Fin w → K) :
    (eliminate O K w m v).steps ≤ m*w*(w+1) := by
  induction w generalizing m with
  | zero => simp [eliminate,Computation.pure]
  | succ w ih =>
    cases m with
    | zero => simp [eliminate,Computation.pure]
    | succ m =>
      let p := (pivot O K m (fun i => v i 0)).value
      have hp := pivot_cost O K m (fun i => v i 0)
      by_cases h : (lesser O K (v p 0) 0).value = true
      · have cost : (eliminate O K (w+1) (m+1) v).steps =
            m + (1 + (eliminate O K w (m+1) (fun i j => v i j.succ)).steps) := by
          simp only [eliminate,Computation.bind,Computation.map,hp]
          change m + (1 + (if (lesser O K (v p 0) 0).value then _ else _ : Computation (Frame K (w+1) (m+1))).steps) = _
          rw [if_pos h]
        rw [cost]
        have hx := ih (m+1) (fun i j => v i j.succ)
        nlinarith
      · let q := (ratios v p).value
        let t := (cleared v p q).value
        have cost : (eliminate O K (w+1) (m+1) v).steps =
            m + (1 + ((m+1) + ((m+1)*(w*2) + (eliminate O K w (m+1) t).steps))) := by
          simp only [eliminate,Computation.bind,Computation.map,hp]
          change m + (1 + (if (lesser O K (v p 0) 0).value then _ else _ : Computation (Frame K (w+1) (m+1))).steps) = _
          rw [if_neg h]
          change m + (1 + ((ratios v p).steps + ((cleared v p q).steps + _))) = _
          rw [ratios_steps,cleared_steps]
        rw [cost]
        have hx := ih (m+1) t
        nlinarith

theorem elimination_cubic (w m : ℕ) (v : Fin m → Fin w → K) :
    (eliminate O K w m v).steps ≤ (w+m)^3 := by
  apply (elimination_steps O K w m v).trans
  cases m with
  | zero => simp
  | succ m =>
    rw [pow_succ,pow_two]
    apply Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

end Paper7.TreeDescent.Elimination

#print axioms Paper7.TreeDescent.Elimination.elimination_cubic
