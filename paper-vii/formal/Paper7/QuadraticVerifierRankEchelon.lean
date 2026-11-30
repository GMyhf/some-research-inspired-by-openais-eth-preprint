import Paper7.QuadraticVerifierRankRows

/-! Gaussian elimination of actual quadratic coefficients. Every pivot
clears its column in every subsequent row. All affine dependencies
survive as equations and therefore participate in the next phase. -/

namespace Paper7.QuadraticVerifier.RankReduction
open scoped BigOperators

def Holds (qs : List (Poly n)) (x : X n) := ∀ q∈qs, q.eval x=0

@[simp] theorem holds_nil (x : X n) : Holds [] x := by simp [Holds]
@[simp] theorem holds_cons (q : Poly n) (qs : List (Poly n)) (x : X n) :
    Holds (q::qs) x ↔ q.eval x=0 ∧ Holds qs x := by simp [Holds]

theorem holds_clear (c : Col n) (p : Poly n) (qs : List (Poly n)) (x : X n)
    (hit : p.eval x=0) : Holds (qs.map (clearColumn c p)) x ↔ Holds qs x := by
  simp [Holds,clear_at_zero c p _ x hit]

inductive PivotRows : List (Poly n) → Prop
  | nil : PivotRows []
  | cons (c : Col n) {p : Poly n} {ps : List (Poly n)} (on : mixed p c=1)
      (off : ∀ q∈ps, mixed q c=0) (rest : PivotRows ps) : PivotRows (p::ps)

theorem PivotRows.independent {qs : List (Poly n)} (h : PivotRows qs) :
    ∀ v : X qs.length, (∀ c, (∑ i,mixed (qs.get i) c*v i)=0) → ∀ i, v i=0 := by
  induction h with
  | nil => exact fun _ _ i => Fin.elim0 i
  | @cons c p ps on off rest ih =>
    intro v all
    change X (ps.length+1) at v
    have split (j : Col n) :
        mixed p j*v 0+∑ i : Fin ps.length,mixed (ps.get i) j*v i.succ=0 := by
      have h := all j
      change (∑ i : Fin (ps.length+1), mixed ((p::ps).get i) j*v i)=0 at h
      rw [Fin.sum_univ_succ] at h
      exact h
    have z : v 0=0 := by
      have parts : (∑ i : Fin ps.length,mixed (ps.get i) c*v i.succ)=0 := Finset.sum_eq_zero
        (fun i _ => by rw [off _ (List.get_mem _ _),zero_mul])
      simpa only [on,one_mul,parts,add_zero] using split c
    have child := ih (fun i => v i.succ) (fun j => by simpa only [z,mul_zero,zero_add] using split j)
    exact Fin.forall_fin_succ.mpr ⟨z,child⟩

def clearRows (c : Col n) (p : Poly n) : List (Poly n) → List (Poly n) × ℕ
  | [] => ([],0)
  | q::qs =>
    let rest := clearRows c p qs
    if mixed q c=0 then (q::rest.1,rest.2) else (plus q p::rest.1,rest.2+1)

theorem clearRows_eq (c : Col n) (p : Poly n) (qs : List (Poly n)) :
    (clearRows c p qs).1=qs.map (clearColumn c p) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => by_cases h : mixed q c=0 <;> simp [clearRows,clearColumn,h,ih]

theorem clearRows_additions (c : Col n) (p : Poly n) (qs : List (Poly n)) :
    (clearRows c p qs).2≤qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => by_cases h : mixed q c=0 <;> simp [clearRows,h] <;> omega

structure Echelon (source : List (Poly n)) where
  quad : List (Poly n)
  lin : List (Poly n)
  leading : PivotRows quad
  affine : ∀ q∈lin, ∀ c, mixed q c=0
  keep : ∀ c, (∀ q∈source, mixed q c=0) → ∀ q∈quad, mixed q c=0
  correct : ∀ x, Holds source x ↔ Holds quad x ∧ Holds lin x
  lengths : quad.length+lin.length=source.length
  tests : ℕ
  additions : ℕ
  tests_le : tests≤source.length*(n*n+source.length)
  additions_le : additions≤source.length^2

def emptyEchelon (n : ℕ) : Echelon ([] : List (Poly n)) :=
  ⟨[],[],.nil,by simp,by simp,by simp,rfl,0,0,by simp,by simp⟩

def echelonAux : (fuel : ℕ) → (source : List (Poly n)) → source.length≤fuel → Echelon source
  | _,[],_ => emptyEchelon n
  | 0,_::_,cap => False.elim (by simp at cap)
  | k+1,p::qs,cap =>
    have tailCap : qs.length≤k := by simpa using cap
    let picked := seek p (columns n)
    have examined : picked.2≤n*n := (seek_length p (columns n)).trans_eq (columns_length n)
    match hp : picked.1 with
    | none =>
      let R := echelonAux k qs tailCap
      ⟨R.quad,p::R.lin,R.leading,
        by intro q mem c; rcases List.mem_cons.mp mem with rfl | inside
           · exact crossPivot_none _ hp c
           · exact R.affine q inside c,
        fun c zero => R.keep c (fun q h => zero q (List.mem_cons_of_mem _ h)),
        by intro x; rw [holds_cons,R.correct,holds_cons]; tauto,
        by simp only [List.length_cons]; have := R.lengths; omega,
        R.tests+picked.2,R.additions,
        by simp only [List.length_cons]; nlinarith only [R.tests_le,examined],
        by exact R.additions_le.trans (Nat.pow_le_pow_left (Nat.le_succ _) 2)⟩
    | some c =>
      let pass := clearRows c p qs
      let tail := pass.1
      have asMap : tail=qs.map (clearColumn c p) := clearRows_eq _ _ _
      have length : tail.length=qs.length := by rw [asMap,List.length_map]
      let R := echelonAux k tail (length ▸ tailCap)
      have on := crossPivot_some p hp
      have tailZero : ∀ q∈tail,mixed q c=0 := by
        intro q h; rw [asMap] at h; obtain ⟨s,_,rfl⟩ := List.mem_map.mp h; exact cleared c p s on
      ⟨p::R.quad,R.lin,.cons c on (R.keep c tailZero) R.leading,R.affine,
        by intro j all q h
           rcases List.mem_cons.mp h with rfl | hq
           · exact all _ (List.mem_cons_self)
           · apply R.keep j _ _ hq
             intro t ht; rw [asMap] at ht; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
             exact clear_preserves c p s j (all p List.mem_cons_self) (all s (List.mem_cons_of_mem _ hs)),
        by intro x
           rw [holds_cons,holds_cons]
           constructor
           · rintro ⟨zero,rest⟩
             have cond := (R.correct x).mp (asMap ▸ (holds_clear c p qs x zero).mpr rest)
             exact ⟨⟨zero,cond.1⟩,cond.2⟩
           · rintro ⟨⟨zero,piv⟩,aff⟩
             exact ⟨zero,(holds_clear c p qs x zero).mp (asMap ▸ (R.correct x).mpr ⟨piv,aff⟩)⟩,
        by have sz := R.lengths; rw [length] at sz
           simp only [List.length_cons]; omega,
        R.tests+picked.2+qs.length,R.additions+pass.2,
        by have h := R.tests_le; rw [length] at h
           simp only [List.length_cons]; nlinarith only [h,examined],
        by have h := R.additions_le; rw [length] at h
           have add : pass.2≤qs.length := clearRows_additions _ _ _
           simp only [List.length_cons]; nlinarith only [h,add]⟩
termination_by structural fuel _ _ => fuel

def echelon (source : List (Poly n)) : Echelon source := echelonAux source.length source le_rfl

end Paper7.QuadraticVerifier.RankReduction

#print axioms Paper7.QuadraticVerifier.RankReduction.PivotRows.independent
#print axioms Paper7.QuadraticVerifier.RankReduction.echelon
