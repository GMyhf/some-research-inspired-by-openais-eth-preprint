import Paper7.FourCloneMomentConditional

/-! A complete deterministic pass through the public coordinates.
Each tested candidate evaluates one local sum over at most q^h
choices. Both successful decrease and the final integer potential
are proved for the implemented fold, including a zero-length seed. -/
noncomputable section
namespace Paper7.FourCloneMoment.Conditional
open scoped BigOperators
variable {n q h:ℕ}
def fix_ (T:List (Term n q h)) (p:0<q) (x:Seed n q) (j:Fin n):Seed n q:=
  if (x j).isSome then x else set_ x j (best T x j p)
def finish (T:List (Term n q h)) (p:0<q) (x:Seed n q) (xs:List (Fin n)):Seed n q:=xs.foldl (fix_ T p) x
theorem no_increase (T:List (Term n q h)) (p:0<q) (x:Seed n q) (j:Fin n):
    score T (fix_ T p x j)≤score T x:=by
  cases eq_:x j with
  | none=>simpa [fix_,eq_] using decreases x T j p eq_
  | some v=>simp [fix_,eq_]
theorem fixed (T:List (Term n q h)) (p:0<q) (x:Seed n q) (j i:Fin n):
    ((fix_ T p x j) i).isSome=true ↔ (x i).isSome=true ∨ i=j:=by
  by_cases old:(x j).isSome=true
  · simp only [fix_,old,if_true];constructor
    · exact Or.inl
    · rintro (u|rfl);exact u;exact old
  · simp only [fix_,old];by_cases eq_:i=j
    · subst i;simp [set_]
    · simp [set_,eq_]
theorem fold (T:List (Term n q h)) (p:0<q) (x:Seed n q) (xs:List (Fin n)):
    score T (finish T p x xs)≤score T x ∧ ∀i,((finish T p x xs) i).isSome=true ↔ (x i).isSome=true ∨ i∈xs:=by
  induction xs generalizing x with
  | nil=>simp [finish]
  | cons j js ih=>
    change score T (finish T p (fix_ T p x j) js)≤_ ∧ _
    have rec_:=ih (fix_ T p x j)
    refine ⟨rec_.1.trans (no_increase T p x j),?_⟩
    intro i;change (((finish T p (fix_ T p x j) js) i).isSome=true) ↔ _
    rw [rec_.2,fixed,List.mem_cons,or_assoc]
def output (T:List (Term n q h)) (p:0<q):Fin n→Fin q:=
  fun i=>(finish T p (fun _=>none) (List.finRange n) i).getD ⟨0,p⟩
theorem completed (T:List (Term n q h)) (p:0<q):
    finish T p (fun _=>none) (List.finRange n)=fun i=>some (output T p i):=by
  funext i
  have done:=((fold T p (fun _=>none) (List.finRange n)).2 i).mpr (Or.inr (List.mem_finRange i))
  unfold output
  cases br:finish T p (fun _=>none) (List.finRange n) i <;>simp [br] at done ⊢
theorem final_term (x:Fin n→Fin q) (t:Term n q h):
    term (fun i=>some (x i)) t=(q:ℤ)^h*t.value (fun i=>x i.val):=by
  have plus:t.used.card+(h-t.used.card)=h:=Nat.add_sub_of_le t.bound
  have fv(v:t.used→Fin q):fill (fun i=>some (x i)) t v=fun i=>x i.val:=rfl
  rw [term];simp_rw [fv]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow]
  rw [←mul_assoc,←pow_add,Nat.add_comm,plus]
theorem derandomize (T:List (Term n q h)) (p:0<q):
    (q:ℤ)^h*(T.map (fun t=>t.value (fun i=>output T p i.val))).sum≤score T (fun _=>none):=by
  have good:=(fold T p (fun _=>none) (List.finRange n)).1
  rw [completed] at good
  have point (xs:List (Term n q h)) (x:Fin n→Fin q):
      score xs (fun i=>some (x i))=(q:ℤ)^h*(xs.map (fun t=>t.value (fun i=>x i.val))).sum:=by
    induction xs with
    | nil=>simp [score]
    | cons t ts ih=>change term _ t+score ts _=_;rw [final_term,ih];simp [mul_add]
  rw [point] at good;exact good
theorem local_visits (t:Term n q h) (p:0<q):Fintype.card (t.used→Fin q)≤q^h:=by
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  exact Nat.pow_le_pow_right p t.bound
end Paper7.FourCloneMoment.Conditional
#print axioms Paper7.FourCloneMoment.Conditional.derandomize
#print axioms Paper7.FourCloneMoment.Conditional.local_visits
