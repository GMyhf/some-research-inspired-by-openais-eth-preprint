import Paper7.QuadraticVerifierCubic

/-! Square-free normalization of printed monomials on the Boolean
cube and the small-ball decision algorithm for these same cubics. -/
namespace Paper7.QuadraticVerifier.GateRows
open Finset NormalBarrier TruthComposition
open scoped BigOperators Classical
variable {A I:Type} [DecidableEq A]

def supportCoeff (q:Raw A) (U:Finset A) : F := (q.map fun m=>if m.2.toFinset=U then m.1 else 0).sum

def point (X:Finset A) (i:A) : F := if i∈X then 1 else 0

theorem monomial (v:List A) (x:Finset A) :
    (v.map (point x)).prod=if v.toFinset⊆x then 1 else 0 := by
  induction v with
  | nil=>simp
  | cons a v ih=>by_cases h:a∈x <;> by_cases sub:v.toFinset⊆x <;> simp [point,ih,h,sub,Finset.insert_subset_iff]

theorem restricted_eval (q:Raw A) (x:Finset A) : anf (supportCoeff q) x=eval q (point x) := by
  induction q with
  | nil=>simp [eval,anf,supportCoeff]
  | cons m q ih=>
    rw [anf] at *
    simp only [supportCoeff,List.map_cons,List.sum_cons,Finset.sum_add_distrib,eval,monomial] at *
    rw [ih];congr 1
    rw [Finset.sum_ite_eq]
    by_cases sub:m.2.toFinset⊆x <;> simp [sub]

theorem normalized_degree (q:Raw A) (d:ℕ) (hp:within d q) : degreeAtMost d (supportCoeff q) := by
  intro U high
  unfold supportCoeff
  apply List.sum_eq_zero
  intro c hc
  obtain ⟨m,hm,rfl⟩:=List.mem_map.mp hc
  have small : m.2.toFinset.card≤d:=m.2.toFinset_card_le.trans (hp m hm)
  exact if_neg (fun eq=>by rw [eq] at small;omega)

theorem cubic_detect (C:Circuit I) :
    (∃U:Finset (Var C),eval (cubic C) (point U)≠0) ↔
      ∃U:Finset (Var C),U.card≤3 ∧ eval (cubic C) (point U)≠0 := by
  classical
  simp_rw [←restricted_eval]
  exact degree_ball 3 _ (normalized_degree _ _ (cubic_shape C).2)

theorem quadratic_ones {n:ℕ} (q:Poly n) :
    (2:ℤ)*((univ.filter fun x:X n=>q.eval x≠0).card:ℤ)=2^n-(solve n q).value := by
  rw [solve_correct,gap,phase_count,card_cube,Nat.cast_pow,Nat.cast_ofNat];ring

theorem recover (C:Circuit I) [Fintype I] :
    (2^(Fintype.card I+C.length+(C.length+1))-2*((ones C).card:ℤ))/2^(C.length+1)=(accepts C).card := by
  rw [←metric,Int.mul_ediv_cancel_left _ (by positivity)]

end Paper7.QuadraticVerifier.GateRows
#print axioms Paper7.QuadraticVerifier.GateRows.cubic_detect
#print axioms Paper7.QuadraticVerifier.GateRows.recover
