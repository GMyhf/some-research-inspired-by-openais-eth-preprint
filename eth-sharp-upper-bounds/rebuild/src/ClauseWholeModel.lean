import ClauseLiteralRun

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpETH.Compact.NativeSupportNormalize (records records_cons)
open SharpUpper.Canonical (signed pair_length)

structure BoundedClause where
  n : Nat
  k : Nat
  codes : List { c : Nat // c/2 < n }
  width : codes.length ≤ k

def BoundedClause.stateTerms (s : BoundedClause) : List (Finset (Fin s.n)) :=
  s.codes.foldl (fun ts c => ts.flatMap fun S =>
    (CodedTerm.mk s.n c.val c.property S).inner.terms) [∅]

theorem flatten_records {n : Nat} (f : Finset (Fin n) → List (Finset (Fin n)))
    (L : List (Finset (Fin n))) :
    records (L.flatMap f) = L.flatMap (fun S => records (f S)) := by
  have append_records (U V : List (Finset (Fin n))) :
      records (U ++ V) = records U ++ records V := by
    induction U with
    | nil => simp [records, SharpUpper.Canonical.serial]
    | cons x xs ih =>
      simp only [List.cons_append, records_cons, ih]
      simp [← SharpETH.Compact.NativeSupportNormalize.pair_cat, List.append_assoc]
  induction L with
  | nil => simp [records, SharpUpper.Canonical.serial]
  | cons x xs ih => simp only [List.flatMap_cons, append_records, ih]

theorem batch_matches {n code : Nat} (valid : code/2<n)
    (L : List (Finset (Fin n))) :
    (LiteralBatch.mk n code valid L).out =
    records (L.flatMap (fun S => (CodedTerm.mk n code valid S).inner.terms)) := by
  rw [flatten_records]
  rfl

def codedTerms (n code : Nat) (valid : code/2<n) (S : Finset (Fin n)) : List (Finset (Fin n)) :=
  (CodedTerm.mk n code valid S).inner.terms
theorem terms_length {n code : Nat} (valid : code/2<n)
    (L : List (Finset (Fin n))) :
    (L.flatMap (codedTerms n code valid)).length ≤ 2*L.length := by
  induction L with
  | nil => simp
  | cons S L ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append]
    have h : (CodedTerm.mk n code valid S).inner.terms.length ≤ 2 := by
      unfold TermStep.terms
      split <;> simp
    change (codedTerms n code valid S).length ≤ 2 at h
    omega

theorem fold_length {n : Nat} (C : List {c : Nat // c/2<n})
    (L : List (Finset (Fin n))) :
    (C.foldl (fun ts c => ts.flatMap fun S =>
      (CodedTerm.mk n c.val c.property S).inner.terms) L).length ≤ 2^C.length*L.length := by
  induction C generalizing L with
  | nil => simp
  | cons c C ih =>
    rw [List.foldl_cons, List.length_cons, pow_succ, Nat.mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ (terms_length c.property L))

#print axioms flatten_records
#print axioms batch_matches
#print axioms fold_length

def BoundedClause.Pending (s : BoundedClause) (j : Nat) : List (Finset (Fin s.n)) :=
  (s.codes.take j).foldl (fun ts c => ts.flatMap fun S =>
    (CodedTerm.mk s.n c.val c.property S).inner.terms) [∅]

theorem pending_length (s : BoundedClause) (j : Nat) :
    (s.Pending j).length ≤ 2^s.k := by
  have h : (s.codes.take j).length ≤ s.k := (show (s.codes.take j).length ≤ s.codes.length by simp).trans s.width
  unfold BoundedClause.Pending
  simpa only [List.length_singleton,Nat.mul_one] using
    (fold_length (s.codes.take j) [∅]).trans
      (by simpa only [List.length_singleton,Nat.mul_one] using Nat.pow_le_pow_right (by decide : 0<2) h)

theorem pending_step (s : BoundedClause) (j : Nat) (h : j<s.codes.length) :
    s.Pending (j+1) = (s.Pending j).flatMap
      (fun S => (CodedTerm.mk s.n s.codes[j].val s.codes[j].property S).inner.terms) := by
  simp only [BoundedClause.Pending]
  rw [List.take_succ_eq_append_getElem h, List.foldl_append]
  rfl

#print axioms pending_length
#print axioms pending_step

end SharpETH.GeneralSender.ClauseBank
