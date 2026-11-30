import Paper7.QuadraticVerifierRankEchelon
import Paper7.QuadraticVerifierRankAffine

/-! Repeated Gaussian elimination followed by a solved affine coordinate
substitution. A terminal system contains independent quadratic rows.
Its parameters are in bijection with the input solutions. -/

namespace Paper7.QuadraticVerifier.RankReduction

inductive Action (lin : List (Poly n)) where
  | done (ok : ∀ q∈lin, ∀ x, q.eval x=0)
  | stop (bad : ∀ x, ¬Holds lin x)
  | solve (q : Poly n) (p : Fin n) (inside : q∈lin) (hit : (affinePart q).l p=1)

def inspect : (lin : List (Poly n)) → (∀ q∈lin, ∀ c, mixed q c=0) → Action lin
  | [], _ => .done (by simp)
  | q::qs, aff =>
    match hp : pivot (affinePart q) with
    | some p => .solve q p List.mem_cons_self (pivot_some hp)
    | none =>
      have constant (x : X n) : q.eval x=q.c := by
        rw [affine_eval q (aff q List.mem_cons_self), affine_constant _ (pivot_none hp)]
        rfl
      if z : q.c=0 then
        match inspect qs (fun r hr => aff r (List.mem_cons_of_mem _ hr)) with
        | .done tail => .done (by intro r h x; rcases List.mem_cons.mp h with rfl | mem
                                  · exact (constant x).trans z
                                  · exact tail r mem x)
        | .stop no => .stop (fun x yes => no x ((holds_cons _ _ _).mp yes).2)
        | .solve r i mem eq => .solve r i (List.mem_cons_of_mem _ mem) eq
      else .stop (fun x yes => z ((constant x).symm.trans (yes q List.mem_cons_self)))

inductive Result (source : List (Poly n)) where
  | inconsistent (noSolutions : ∀ x, ¬Holds source x)
  | reduced (dim : ℕ) (rows : List (Poly dim)) (up : X dim →ᵃ[F] X n) (down : X n →ₗ[F] X dim)
      (independent : PivotRows rows) (dim_le : dim≤n) (rows_le : rows.length≤source.length)
      (solution_iff : ∀ y, Holds rows y ↔ Holds source (up y))
      (left_inv : ∀ y, down (up y)=y)
      (right_inv : ∀ x, Holds source x → up (down x)=x)

def finish (R : Echelon source) (zero : ∀ q∈R.lin, ∀ x, q.eval x=0) : Result source :=
  .reduced _ R.quad (AffineMap.id _ _) LinearMap.id R.leading le_rfl (by have := R.lengths; omega)
    (fun x => ⟨fun yes => (R.correct x).mpr ⟨yes,fun q h => zero q h x⟩,fun yes => ((R.correct x).mp yes).1⟩)
    (fun _ => rfl) (fun _ _ => rfl)

theorem holds_replace (rows : List (Poly (n+1))) (h : Affine (n+1)) (p : Fin (n+1)) (y : X n) :
    Holds (rows.map (replace h p)) y ↔ Holds rows (fill h p y) := by simp [Holds,replace_eval]

def extend (rows : List (Poly (n+1))) (h : Affine (n+1)) (p : Fin (n+1))
    (hit : h.l p=1) (necessary : ∀ x, Holds rows x → h.eval x=0)
    (child : Result (rows.map (replace h p))) : Result rows :=
  match child with
  | .inconsistent no =>
    .inconsistent (by
      intro x yes
      apply no (x∘p.succAbove)
      apply (holds_replace ..).mpr
      rwa [solution_fill h p hit (necessary x yes)])
  | .reduced d final up down indep cap len iff left right =>
    .reduced d final ((fillMap h p).comp up) (down.comp (removeMap p)) indep
      (cap.trans (Nat.le_succ _)) (by simpa using len)
      (fun y => (iff y).trans (holds_replace ..))
      (by intro y; change down (fill h p (up y) ∘ p.succAbove)=y; rw [remove_fill,left])
      (by intro x yes
          have back := solution_fill h p hit (necessary x yes)
          have sub : Holds (rows.map (replace h p)) (x∘p.succAbove) := (holds_replace ..).mpr (by rw [back]; exact yes)
          change fill h p (up (down (x∘p.succAbove)))=x
          rw [right _ sub,back])

def stage (rows : List (Poly n))
    (use : ∀ (q : Poly n) (p : Fin n), (affinePart q).l p=1 →
      (∀ x, Holds rows x → (affinePart q).eval x=0) → Result rows) : Result rows :=
  let R := echelon rows
  match inspect R.lin R.affine with
  | .stop no => .inconsistent (fun x h => no x ((R.correct x).mp h).2)
  | .done done => finish R done
  | .solve q p mem hit => use q p hit
      (fun x h => (affine_eval q (R.affine q mem) x).symm.trans (((R.correct x).mp h).2 q mem))

/-- The recursion decreases the number of variables. Contradictions stop
immediately. New affine dependencies exposed by a substitution are
recomputed from the current full coefficient tables. -/
def reduce : (n : ℕ) → (rows : List (Poly n)) → Result rows
  | 0,rows => stage rows (fun _ p => Fin.elim0 p)
  | k+1,rows => stage rows (fun q p hit necessary =>
      extend rows (affinePart q) p hit necessary (reduce k (rows.map (replace (affinePart q) p))))

end Paper7.QuadraticVerifier.RankReduction

#print axioms Paper7.QuadraticVerifier.RankReduction.reduce
