import ParityInputs

/-! Exact per-monomial high variable substitution and subsequent parity
normalization. A row's occurrence tally is not its monomial identity. -/
namespace SharpETH.Compact.HighSubstitute
variable {V : Type} [DecidableEq V]

/-- Separate true/false supplied high variables are substituted physically
below. Reuse the frozen integer count identity; parity normalization
is a separate operation. -/
theorem exact_count (terms : List (Finset V)) (T F free : Finset V)
    (hTF : Disjoint T F) (hAF : Disjoint free F) :
    monomialCount (restrictTerms terms T F) free = monomialCount terms (free∪T) :=
  restrictTerms_count terms T F free hTF hAF

theorem surviving_support {T F : Finset V} {terms : List (Finset V)} {R : Finset V}
    (h : R∈restrictTerms terms T F) :
    ∃ S∈terms, R=S \ T ∧ Disjoint R (T∪F) := by
  obtain ⟨S,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨hm,hd⟩ := List.mem_filter.mp mem
  refine ⟨S,hm,rfl,Finset.disjoint_left.mpr ?_⟩
  intro v vr vh
  obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp vr
  exact (Finset.mem_union.mp vh).elim ht (Finset.disjoint_left.mp (of_decide_eq_true hd) hs)
/-- Toggle exactly one *equal monomial*. Different monomials using a
common variable never cancel; constant monomials use the empty support. -/
def toggle (S : Finset V) (a : List (Finset V)) :=
  if S∈a then a.erase S else S::a

def normalize : List (Finset V) → List (Finset V)
  | [] => []
  | S::ts => toggle S (normalize ts)

private theorem erase_sum {R : Type} [AddCommMonoid R] (f : Finset V → R)
    (S : Finset V) (a : List (Finset V)) (ha : S∈a) :
    (a.map f).sum = f S + ((a.erase S).map f).sum := by
  induction a with
  | nil => cases ha
  | cons X xs ih =>
    by_cases q : X=S
    · subst X
      simp
    · have tail : S∈xs := (List.mem_cons.mp ha).resolve_left (Ne.symm q)
      simp only [List.erase_cons,beq_iff_eq,q,if_false,List.map_cons,List.sum_cons]
      rw [ih tail]
      exact add_left_comm ..

def residue (terms : List (Finset V)) (A : Finset V) : ZMod 2 :=
  ((terms.map fun t=>(if t⊆A then 1 else 0 : ZMod 2))).sum

theorem residue_eq (terms : List (Finset V)) (A : Finset V) :
    residue terms A = (monomialCount terms A : ZMod 2) := by
  induction terms with
  | nil => simp [residue,monomialCount]
  | cons t ts ih =>
    unfold residue at ih ⊢
    simp only [List.map_cons,List.sum_cons,ih]
    by_cases h : t⊆A <;> simp [monomialCount,h,Nat.cast_succ,add_comm]

theorem normalize_residue (terms : List (Finset V)) (A : Finset V) :
    residue (normalize terms) A = residue terms A := by
  have additive (S : Finset V) (q : List (Finset V)) :
      residue (toggle S q) A = (if S⊆A then 1 else 0)+residue q A := by
    by_cases h:S∈q
    · have hh := erase_sum (fun t=>(if t⊆A then 1 else 0: ZMod 2)) S q h
      change residue q A = _+residue (q.erase S) A at hh
      rw [toggle,if_pos h,hh,←add_assoc]
      have twice : (if S⊆A then 1 else 0 :ZMod 2)+(if S⊆A then 1 else 0)=0 := by
        split <;> decide
      rw [twice,zero_add]
    · simp [toggle,h,residue]
  induction terms with
  | nil => rfl
  | cons S ts ih =>
    change residue (toggle S (normalize ts)) A = _
    rw [additive,ih]
    rfl

theorem restricted_parity (terms : List (Finset V)) (T F free : Finset V)
    (hTF : Disjoint T F) (hAF : Disjoint free F) :
    (monomialCount (normalize (restrictTerms terms T F)) free : ZMod 2)
       = (monomialCount terms (free∪T) : ZMod 2) := by
  rw [←residue_eq,normalize_residue,residue_eq,exact_count terms T F free hTF hAF]
#print axioms exact_count
#print axioms surviving_support
#print axioms normalize_residue
#print axioms restricted_parity
end SharpETH.Compact.HighSubstitute


