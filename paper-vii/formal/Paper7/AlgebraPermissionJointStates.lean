import Paper7.AlgebraPermissionDegree
import Mathlib.Algebra.MvPolynomial.Funext

/-! Interpolate an arbitrary decoder on the *joint* finite image of affine
combinations of actual scalar entrances. Pairwise coordinate factors give
degree at most M-1 over any field, including finite fields. -/

namespace Paper7.PermissionJointStates

open MvPolynomial Finset
open scoped Classical BigOperators

variable {F : Type} [Field F] {t m : ℕ}

noncomputable def affine (b : F) (a : Fin t→F) : MvPolynomial (Fin t) F :=
  C b + ∑ i, C (a i) * X i

theorem affine_degree (b : F) (a : Fin t→F) : (affine b a).totalDegree ≤ 1 := by
  apply (totalDegree_add ..).trans (max_le (by simp) ?_)
  apply (totalDegree_finset_sum ..).trans (Finset.sup_le _)
  intro i _
  exact (totalDegree_mul ..).trans (by simp)

theorem affine_eval (b : F) (a z : Fin t→F) : eval z (affine b a) = b + ∑ i, a i * z i := by
  simp [affine]

variable (S : Finset (Fin m→F)) (coord : Fin m → MvPolynomial (Fin t) F)

private noncomputable def distinguish {x y : Fin m→F} (h : x≠y) : Fin m :=
  (Function.ne_iff.mp h).choose

omit [Field F] in
private theorem distinguish_spec {x y : Fin m→F} (h : x≠y) :
    x (distinguish h) ≠ y (distinguish h) := (Function.ne_iff.mp h).choose_spec

noncomputable def edge (x y : S) : MvPolynomial (Fin t) F :=
  if h : x.val=y.val then 1 else
    let j := distinguish h
    C ((x.val j-y.val j)⁻¹) * (coord j - C (y.val j))

theorem edge_degree (linear : ∀ j, (coord j).totalDegree ≤ 1) (x y : S) :
    (edge S coord x y).totalDegree ≤ 1 := by
  unfold edge
  split
  · simp
  · apply (totalDegree_mul ..).trans
    simp only [totalDegree_C,zero_add]
    exact (totalDegree_sub ..).trans (max_le (linear _) (by simp))

theorem edge_diagonal (x y : S) (v : Fin t→F) (h : ∀ j, eval v (coord j) = x.val j) :
    eval v (edge S coord x y) = 1 := by
  unfold edge
  split
  · simp
  · next ne =>
    let j := distinguish ne
    have nz : x.val j-y.val j ≠ 0 := sub_ne_zero.mpr (distinguish_spec ne)
    simp only [map_mul,eval_C,map_sub,h]
    exact inv_mul_cancel₀ nz

theorem edge_zero (x y : S) (ne : x ≠ y) (v : Fin t→F) (h : ∀ j, eval v (coord j) = y.val j) :
    eval v (edge S coord x y) = 0 := by
  have different : x.val ≠ y.val := fun e => ne (Subtype.ext e)
  simp [edge,different,h]

noncomputable def interpolate (f : (Fin m→F) → F) : MvPolynomial (Fin t) F :=
  ∑ x : S, C (f x.val) * ∏ y ∈ univ.erase x, edge S coord x y

theorem degree (f : (Fin m→F) → F) (linear : ∀ j, (coord j).totalDegree ≤ 1) :
    (interpolate S coord f).totalDegree ≤ S.card-1 := by
  apply (totalDegree_finset_sum ..).trans (Finset.sup_le _)
  intro x _
  apply (totalDegree_mul ..).trans
  simp only [totalDegree_C,zero_add]
  apply (totalDegree_finset_prod ..).trans
  have terms := sum_le_sum (s:=univ.erase x) (fun y _ => edge_degree S coord linear x y)
  simpa only [sum_const,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] using terms

theorem value (f : (Fin m→F) → F) (v : Fin t→F) (valid : (fun j => eval v (coord j)) ∈ S) :
    eval v (interpolate S coord f) = f (fun j => eval v (coord j)) := by
  let x : S := ⟨fun j => eval v (coord j),valid⟩
  have own (j) : eval v (coord j) = x.val j := rfl
  simp only [interpolate,map_sum,map_mul,eval_C,map_prod]
  rw [sum_eq_single x]
  · rw [prod_eq_one (fun y _ => edge_diagonal S coord x y v own),mul_one]
  · intro y _ ne
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.mpr ⟨ne.symm,mem_univ x⟩) (edge_zero S coord y x ne v own))
  · simp

def observe (c : Fin m → F) (a : Fin m → Fin t→F) (z : Fin t→F) (j : Fin m) := c j + ∑ i, a j i*z i

noncomputable def image {X Y : Type} [Fintype X] [Fintype Y] (c : Fin m→F) (a : Fin m→Fin t→F)
    (z : X→Y→Fin t→F) : Finset (Fin m→F) := univ.image (fun xy : X×Y => observe c a (z xy.1 xy.2))

theorem actual {X Y : Type} [Fintype X] [Fintype Y] (c : Fin m→F) (a : Fin m→Fin t→F)
    (z : X→Y→Fin t→F) (f : (Fin m→F)→F) :
    ∃ P : MvPolynomial (Fin t) F, P.totalDegree ≤ (image c a z).card-1 ∧
      ∀ x y, eval (z x y) P = f (observe c a (z x y)) := by
  let D := image c a z
  let C (j : Fin m) := affine (c j) (a j)
  refine ⟨interpolate D C f,degree D C f (fun j=>affine_degree ..),?_⟩
  intro x y
  have e : (fun j => eval (z x y) (C j)) = observe c a (z x y) := by funext j; exact affine_eval .. 
  have valid : observe c a (z x y) ∈ D := mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩
  exact (value D C f _ (e ▸ valid)).trans (congrArg f e)

theorem separating [Infinite F] (T : Finset (Fin m→F)) :
    ∃ weight : Fin m→F, Function.Injective (fun x : T => ∑ i, x.val i * weight i) := by
  let Off := {q : T×T // q.1 ≠ q.2}
  let diff (q : Off) : MvPolynomial (Fin m) F :=
    affine 0 (fun j => q.val.1.val j-q.val.2.val j)
  have nz (q : Off) : diff q ≠ 0 := by
    have ne : q.val.1.val ≠ q.val.2.val := fun h => q.property (Subtype.ext h)
    let j := distinguish ne
    let e (i : Fin m) : F := if j = i then 1 else 0
    intro dead
    have probed := congrArg (eval e) dead
    change eval e (affine 0 _) = eval e 0 at probed
    rw [affine_eval,map_zero,zero_add] at probed
    simp only [e,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,mem_univ,if_true] at probed
    exact (distinguish_spec ne) (sub_eq_zero.mp probed)
  let total : MvPolynomial (Fin m) F := ∏ q : Off, diff q
  have survives : total ≠ 0 := prod_ne_zero_iff.mpr (fun q _ => nz q)
  obtain ⟨v,hv⟩ : ∃ v : Fin m→F, eval v total ≠ 0 := by
    by_contra! h
    exact survives (MvPolynomial.funext (fun v => by rw [h,map_zero]))
  refine ⟨v,fun x y h => ?_⟩
  by_contra ne
  let q : Off := ⟨(x,y),ne⟩
  have each : ∀ t : Off, eval v (diff t) ≠ 0 := by
    dsimp only [total] at hv
    rw [map_prod] at hv
    exact fun t => prod_ne_zero_iff.mp hv t (mem_univ _)
  apply each q
  change eval v (affine 0 (fun i => x.val i-y.val i)) = 0
  rw [affine_eval,zero_add]
  simp only [sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
  exact h

#print axioms degree
#print axioms value
#print axioms actual
#print axioms separating

end Paper7.PermissionJointStates
