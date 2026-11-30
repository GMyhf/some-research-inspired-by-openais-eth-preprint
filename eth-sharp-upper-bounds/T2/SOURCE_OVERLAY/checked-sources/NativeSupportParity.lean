import NativeSupportNormalize

/-! Stable odd representatives are a permutation of the checked modulo-two
reference normalizer. This proof concerns whole support identities. -/
namespace SharpETH.Compact.NativeSupportParity
open NativeSupportNormalize
open NativeHighTerm (mask)
open NativeSupportScan (Site)
open SharpUpper.Canonical (serial)

variable {V : Type} [DecidableEq V]

def stable (all : List (Finset V)) (before : List (Finset V)) : List (Finset V) → List (Finset V)
  | [] => []
  | x::xs => if x ∉ before ∧ all.count x%2=1
    then x::stable all (before++[x]) xs else stable all (before++[x]) xs

theorem mem_stable (all before rest : List (Finset V)) (x : Finset V) :
    x∈stable all before rest ↔ x∈rest ∧ x∉before ∧ all.count x%2=1 := by
  induction rest generalizing before with
  | nil => simp [stable]
  | cons a rest ih =>
    by_cases same : x=a
    · subst a
      by_cases h : x∉before ∧ all.count x%2=1
      · simp [stable,h]
      · simp [stable,h,ih]
    · by_cases h : a∉before ∧ all.count a%2=1
      · simp [stable,h,ih,same]
      · simp [stable,h,ih,same]

theorem stable_nodup (all before rest : List (Finset V)) : (stable all before rest).Nodup := by
  induction rest generalizing before with
  | nil => simp [stable]
  | cons a rest ih =>
    unfold stable
    split
    · apply List.nodup_cons.mpr
      exact ⟨by simp [mem_stable],ih _⟩
    · exact ih _

theorem normalize_nodup (xs : List (Finset V)) : (HighSubstitute.normalize xs).Nodup := by
  induction xs with
  | nil => simp [HighSubstitute.normalize]
  | cons a xs ih =>
    unfold HighSubstitute.normalize HighSubstitute.toggle
    split
    · exact ih.erase _
    · exact List.nodup_cons.mpr ⟨‹_›,ih⟩

theorem reference_count (xs : List (Finset V)) (a : Finset V) :
    (HighSubstitute.normalize xs).count a=xs.count a%2 := by
  induction xs with
  | nil => simp [HighSubstitute.normalize]
  | cons x xs ih =>
    unfold HighSubstitute.normalize HighSubstitute.toggle
    by_cases same : x=a
    · subst x
      by_cases has : a∈HighSubstitute.normalize xs
      · rw [if_pos has,List.count_erase_self,List.count_cons_self,ih]
        have pos := List.count_pos_iff.mpr has
        rw [ih] at pos
        omega
      · rw [if_neg has,List.count_cons_self,List.count_cons_self,ih]
        have zero := List.count_eq_zero_of_not_mem has
        rw [ih] at zero
        omega
    · split
      · rw [List.count_erase_of_ne (Ne.symm same),List.count_cons_of_ne same,ih]
      · rwa [List.count_cons_of_ne same,List.count_cons_of_ne same]

theorem stable_perm (xs : List (Finset V)) :
    (stable xs [] xs).Perm (HighSubstitute.normalize xs) := by
  have count_le (l : List (Finset V)) (h : l.Nodup) (a : Finset V) : l.count a≤1 :=
    List.nodup_iff_count_le_one.mp h _
  apply List.perm_iff_count.mpr
  intro a
  rw [reference_count]
  have hle := count_le _ (stable_nodup xs [] xs) a
  have e : 0<(stable xs [] xs).count a ↔ xs.count a%2=1 := by
    rw [List.count_pos_iff,mem_stable]
    simp only [List.not_mem_nil,not_false_eq_true,true_and]
    exact ⟨And.right,fun h=>⟨List.count_pos_iff.mp (by omega),h⟩⟩
  omega

theorem stable_parity (xs : List (Finset V)) (A : Finset V) :
    HighSubstitute.residue (stable xs [] xs) A=HighSubstitute.residue xs A := by
  rw [←HighSubstitute.normalize_residue xs A]
  exact ((stable_perm xs).map (fun t=>(if t⊆A then 1 else 0 : ZMod 2))).sum_eq

private theorem count_exact {V : Type} [DecidableEq V] (xs : List (Finset V)) (s : Finset V) :
    xs.countP (fun f=>decide (f=s)) = xs.count s := by
  rw [List.count_eq_countP]
  apply List.countP_congr
  intro x _
  by_cases e:x=s <;> simp [e]

theorem site_records (a : Job) (j : Nat) (h : j<a.ts.length) :
    (a.atSite j).output =
      if a.ts[j]∉a.ts.take j ∧ a.ts.count a.ts[j]%2=1 then records [a.ts[j]] else [] := by
  have drop_ := List.drop_eq_getElem_cons h
  have same : a.atSite j = ⟨a.n,a.ts[j],a.ts.take j,a.ts.drop (j+1)⟩ := by
    unfold Job.atSite
    rw [drop_];rfl
  have full : a.ts.take j ++ a.ts[j] :: a.ts.drop (j+1)=a.ts := by
    rw [←drop_,List.take_append_drop]
  rw [same]
  simp only [Site.output,Site.keep,Site.full,Site.before,NativeSupportScan.Job.hits,full,
    List.take_length,count_exact,Bool.and_eq_true,
    decide_eq_true_eq,List.count_pos_iff]
  by_cases b : a.ts[j]∈a.ts.take j <;> by_cases p : a.ts.count a.ts[j]%2=1 <;>
    simp [b,p,records]

theorem traversal_matches (a : Job) (j k : Nat) (h : j+k=a.ts.length) :
    (List.range' j k).flatMap (fun i=>(a.atSite i).output)
      = records (stable a.ts (a.ts.take j) (a.ts.drop j)) := by
  induction k generalizing j with
  | zero =>
    have le : a.ts.length≤j := by omega
    simp [List.drop_eq_nil_iff.mpr le,stable,records,serial]
  | succ k ih =>
    have hj : j<a.ts.length := by omega
    have rest := ih (j+1) (by omega)
    rw [List.range'_succ,List.flatMap_cons,show j+1=j+1 from rfl,rest,site_records a j hj]
    rw [List.drop_eq_getElem_cons hj]
    have take_ := List.take_succ_eq_append_getElem hj
    by_cases flag : a.ts[j]∉a.ts.take j ∧ a.ts.count a.ts[j]%2=1
    · simp only [stable,if_pos flag,take_,←records_append,List.singleton_append]
    · simp only [stable,if_neg flag,take_,List.nil_append]

theorem output_records (a : Job) :
    a.prefix a.ts.length = records (stable a.ts [] a.ts) := by
  unfold Job.prefix
  rw [min_self,List.range_eq_range',traversal_matches a 0 _ (by omega)]
  rfl

theorem actual_stable : Paper7.NativeDfsControl.Files.Computes Job.input
    (fun a=>records (stable a.ts [] a.ts)) :=
  computes_row.congr output_records

/-- On one and the same physically prepared live domain, the word
printed by the ordinary machine retains one representative of each odd
support class and evaluates to the original parity at every assignment. -/
theorem actual_stable_exact :
    Paper7.NativeDfsControl.Files.Computes Job.input
      (fun a=>records (stable a.ts [] a.ts)) ∧
    ∀ (a : Job) (A : Finset (Fin a.n)),
      (stable a.ts [] a.ts).Nodup ∧
      HighSubstitute.residue (stable a.ts [] a.ts) A=HighSubstitute.residue a.ts A :=
  ⟨actual_stable,fun a A=>⟨stable_nodup ..,stable_parity a.ts A⟩⟩

#print axioms actual_stable_exact
#print axioms traversal_matches
#print axioms actual_stable
#print axioms mem_stable
#print axioms stable_perm
#print axioms stable_parity
end SharpETH.Compact.NativeSupportParity



