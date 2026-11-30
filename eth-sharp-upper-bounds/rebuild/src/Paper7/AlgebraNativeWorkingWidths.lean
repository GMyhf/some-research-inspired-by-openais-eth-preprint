import Paper7.AlgebraNativeFiniteRecursion

/-! Actual maximum working widths of the frozen finite-word execution,
including local rows at nodes without child occurrences. -/

namespace Paper7.NativeShadow

open NativeNetwork Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {S A R : Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]

namespace Frozen

variable {N : Net A} (G : Frozen S N)

abbrev Branch (p : ℕ) := (t : G.Point) × (G.Probe × G.Choice p t × Fin 64)

noncomputable def childrenSup (p : ℕ) (f : (t : G.Point)→G.Probe→G.Choice p t→Fin 64→ℕ) : ℕ :=
  univ.sup (fun i : G.Branch p=>f i.1 i.2.1 i.2.2.1 i.2.2.2)

omit [CommRing A] in
theorem le_childrenSup (p : ℕ) (f : (t : G.Point)→G.Probe→G.Choice p t→Fin 64→ℕ)
    (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
    f t j β g ≤ G.childrenSup p f :=
  le_sup (f:=fun i : G.Branch p=>f i.1 i.2.1 i.2.2.1 i.2.2.2) (mem_univ ⟨t,j,β,g⟩)

omit [CommRing A] in
theorem childrenSup_le (p : ℕ) (f : (t : G.Point)→G.Probe→G.Choice p t→Fin 64→ℕ)
    (v : ℕ) (h : ∀t j β g,f t j β g ≤ v) : G.childrenSup p f ≤ v := by
  apply Finset.sup_le
  intro i _
  exact h i.1 i.2.1 i.2.2.1 i.2.2.2

end Frozen

namespace Run

variable {D : Order S A R} {H p : ℕ} {N : Net A}

noncomputable def nominalMax : {p : ℕ}→{N : Net A}→Run D H p N→ℕ
  | p,_,.leaf _ _ _ => p+1
  | p,_,.active _ _ _ G kids =>
      max (p+1) (max (univ.sup (fun t=>G.index p t+1))
        (G.childrenSup p (fun t j β g=>nominalMax (kids t j β g))))

noncomputable def poleMax : {p : ℕ}→{N : Net A}→Run D H p N→ℕ
  | _,_,.leaf _ _ _ => 0
  | p,_,.active _ _ _ G kids =>
      max G.poleBudget (G.childrenSup p (fun t j β g=>poleMax (kids t j β g)))

noncomputable def quotientDepth : {p : ℕ}→{N : Net A}→Run D H p N→ℕ
  | _,_,.leaf _ _ _ => 0
  | p,_,.active _ _ _ G kids =>
      1+G.childrenSup p (fun t j β g=>quotientDepth (kids t j β g))

noncomputable def workingMax : {p : ℕ}→{N : Net A}→Run D H p N→ℕ→ℕ
  | _,_,.leaf _ _ _,w => w
  | p,_,.active _ _ _ G kids,w =>
      max (G.poleBudget+w) (max (univ.sup (G.work p w))
        (G.childrenSup p (fun t j β g=>workingMax (kids t j β g) (G.work p w t))))

theorem nominal_root (T : Run D H p N) : p+1 ≤ nominalMax T := by
  cases T with
  | leaf => exact le_rfl
  | active => exact le_max_left _ _

theorem working_bound (T : Run D H p N) (w : ℕ) :
    workingMax T w ≤ max w (nominalMax T)+(quotientDepth T+1)*poleMax T := by
  induction T generalizing w with
  | leaf p N _ =>
    simp only [workingMax,nominalMax,quotientDepth,poleMax,mul_zero,add_zero]
    exact le_max_left _ _
  | active p N on G kids ih =>
    let T := Run.active p N on G kids
    let P := nominalMax T
    let C := poleMax T
    let d := quotientDepth T
    have gp : G.poleBudget ≤ C := le_max_left _ _
    have dc : 1 ≤ d := by dsimp [d,T,quotientDepth];omega
    have nq (t : G.Point) : G.index p t+1 ≤ P :=
      (le_sup (f:=fun t=>G.index p t+1) (mem_univ t)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have kp (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
        nominalMax (kids t j β g) ≤ P :=
      (G.le_childrenSup p (fun t j β g=>nominalMax (kids t j β g)) t j β g).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    have kc (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
        poleMax (kids t j β g) ≤ C :=
      (G.le_childrenSup p (fun t j β g=>poleMax (kids t j β g)) t j β g).trans (le_max_right _ _)
    have kd (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
        quotientDepth (kids t j β g)+1 ≤ d := by
      have h := G.le_childrenSup p (fun t j β g=>quotientDepth (kids t j β g)) t j β g
      dsimp [d,T,quotientDepth]
      omega
    have work (t : G.Point) : G.work p w t ≤ max w P+C := by
      apply max_le
      · exact (nq t).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))
      · have hw := le_max_left w P
        omega
    change max (G.poleBudget+w) (max (univ.sup (G.work p w))
      (G.childrenSup p (fun t j β g=>workingMax (kids t j β g) (G.work p w t)))) ≤
        max w P+(d+1)*C
    apply max_le
    · have hw := le_max_left w P
      have mul := Nat.le_mul_of_pos_left C (by omega : 0<d+1)
      omega
    · apply max_le
      · apply Finset.sup_le
        intro t _
        have mul := Nat.le_mul_of_pos_left C (by omega : 0<d+1)
        exact (work t).trans (Nat.add_le_add_left mul _)
      · apply G.childrenSup_le
        intro t j β g
        have h := ih t j β g (G.work p w t)
        have small : max (G.work p w t) (nominalMax (kids t j β g)) ≤ max w P+C :=
          max_le (work t) ((kp t j β g).trans ((le_max_right _ _).trans (Nat.le_add_right _ _)))
        have prod := Nat.mul_le_mul (kd t j β g) (kc t j β g)
        apply h.trans
        calc
          _ ≤ (max w P+C)+d*C := Nat.add_le_add small prod
          _ = max w P+(d+1)*C := by ring

theorem root_width (T : Run D H p N) :
    workingMax T (p+1) ≤ nominalMax T+(quotientDepth T+1)*poleMax T := by
  simpa only [max_eq_right (nominal_root T)] using working_bound T (p+1)

#print axioms working_bound
#print axioms root_width

end Run
end Paper7.NativeShadow
