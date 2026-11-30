import Paper7.QuadraticVerifierRankTapeSubstitution
import Paper7.QuadraticVerifierRankReduction

/-! Recover the affine pivot and contradiction decisions from serialized
rows. A selected coordinate is the same least nonzero coefficient as in
the mathematical reducer. All recorded comparisons read the input bits. -/

namespace Paper7.QuadraticVerifier.RankReduction.Tape

def flags (xs : List Bool) : List (Fin n) → Finset (Fin n) × ℕ
  | [] => (∅,0)
  | i::is =>
    let v := linearBit xs i
    let r := flags xs is
    (if v.1 then insert i r.1 else r.1,v.2+r.2)

theorem flags_exact (q : Poly n) (is : List (Fin n)) :
    (flags (encode q) is).1=is.toFinset.filter (fun i => (affinePart q).l i=1) ∧
    (flags (encode q) is).2≤ is.length*probeCost n := by
  induction is with
  | nil => exact ⟨by simp [flags],Nat.zero_le _⟩
  | cons i is ih =>
    have read := linearBit_exact q i
    have cap : (linearBit (encode q) i).2≤probeCost n := by
      unfold probeCost; have := read.cost; omega
    constructor
    · ext j
      by_cases h : (affinePart q).l i=1 <;>
        simp [flags,read.result,bit,h,ih.1] <;> aesop
    · simp only [flags,List.length_cons,Nat.add_mul,one_mul]
      have := ih.2
      omega

def pivotTape (n : ℕ) (xs : List Bool) : Option (Fin n) × ℕ :=
  let v := flags xs (List.finRange n)
  (if h : v.1.Nonempty then some (v.1.min' h) else none,v.2)

theorem pivotTape_exact (q : Poly n) :
    (pivotTape n (encode q)).1=pivot (affinePart q) ∧
    (pivotTape n (encode q)).2≤n*probeCost n := by
  obtain ⟨support,price⟩ := flags_exact q (List.finRange n)
  have all : (List.finRange n).toFinset=Finset.univ := by ext; simp
  rw [all] at support
  constructor
  · unfold pivotTape pivot
    dsimp only
    simp only [support]
  · simpa only [pivotTape,List.length_finRange] using price

inductive Decision (n : ℕ) where
  | done
  | stop
  | solve (q : List Bool) (i : Fin n)

def tag {lin : List (Poly n)} : Action lin → Decision n
  | .done _ => .done
  | .stop _ => .stop
  | .solve q i _ _ => .solve (encode q) i

def inspectBudget (n : ℕ) := n*probeCost n+polyCells n

def inspectTape (n : ℕ) : List (List Bool) → Decision n × ℕ
  | [] => (.done,0)
  | q::qs =>
    let p := pivotTape n q
    match p.1 with
    | some i => (.solve q i,p.2)
    | none =>
        let c := readC q
        if c.1 then (.stop,p.2+c.2) else
          let r := inspectTape n qs
          (r.1,p.2+c.2+r.2)

theorem tag_cons (q : Poly n) (qs : List (Poly n)) (aff : ∀r∈q::qs,∀c,mixed r c=0) :
    tag (inspect (q::qs) aff) =
      match pivot (affinePart q) with
      | some i => .solve (encode q) i
      | none => if q.c=0 then tag (inspect qs (fun r h => aff r (List.mem_cons_of_mem _ h))) else .stop := by
  conv_lhs => rw [inspect]
  split
  · next i hp => simp only [hp,tag]
  · next hp =>
      simp only [hp]
      split
      · split <;> rename_i he <;> rw [he] <;> rfl
      · rfl

theorem inspectTape_exact (qs : List (Poly n)) (aff : ∀q∈qs,∀c,mixed q c=0) :
    (inspectTape n (qs.map encode)).1=tag (inspect qs aff) ∧
    (inspectTape n (qs.map encode)).2≤qs.length*inspectBudget n := by
  induction qs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons q qs ih =>
    let tail := fun r h => aff r (List.mem_cons_of_mem _ h)
    have child := ih tail
    obtain ⟨picked,price⟩ := pivotTape_exact q
    have c := readC_exact q
    have cprice := c.cost
    simp only [List.map_cons,inspectTape,picked,tag_cons,List.length_cons,Nat.add_mul,one_mul]
    cases eq : pivot (affinePart q) with
    | some i =>
      refine ⟨rfl,?_⟩
      dsimp only
      unfold inspectBudget
      omega
    | none =>
      rcases field_zero_or_one q.c with z | one
      · have b : (readC (encode q)).1=false := c.result.trans (by rw [z]; rfl)
        simp only [b,Bool.false_eq_true,if_false,z,if_pos]
        exact ⟨child.1,by have := child.2; unfold inspectBudget at *; omega⟩
      · have ne : q.c≠0 := by rw [one]; decide
        have b : (readC (encode q)).1=true := c.result.trans (by rw [one]; rfl)
        simp only [b,if_true,ne,if_false]
        exact ⟨trivial,by unfold inspectBudget; omega⟩

def substituteList (a : List Bool) (p : Fin (n+1)) : List (List Bool) → List (List Bool) × ℕ
  | [] => ([],0)
  | q::qs =>
    let v := substituteTape a q p
    let rest := substituteList a p qs
    (v.1::rest.1,v.2+rest.2)

theorem substituteList_exact (a : Poly (n+1)) (p : Fin (n+1)) (qs : List (Poly (n+1))) :
    (substituteList (encode a) p (qs.map encode)).1=(qs.map (replace (affinePart a) p)).map encode ∧
    (substituteList (encode a) p (qs.map encode)).2≤qs.length*(polyCells n*(outputBudget n+1)) := by
  induction qs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons q qs ih =>
    obtain ⟨bitseq,price⟩ := substituteTape_exact a q p
    exact ⟨congrArg₂ List.cons bitseq ih.1,by
      simp only [List.map_cons,substituteList,List.length_cons,Nat.add_mul,one_mul]
      have := ih.2
      omega⟩

end Paper7.QuadraticVerifier.RankReduction.Tape

#print axioms Paper7.QuadraticVerifier.RankReduction.Tape.inspectTape_exact
#print axioms Paper7.QuadraticVerifier.RankReduction.Tape.substituteList_exact
