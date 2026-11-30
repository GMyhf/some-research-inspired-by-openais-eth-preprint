import Paper7.QuadraticVerifierPhysicalGateSource

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open Selected

def light (a b i : ℕ):Bool:=decide (a=i) ^^ decide (b=i)
def aggregate (T : ℕ) (id_ : ℕ→ℕ) (row gate : ℕ) (digit : ℕ→Bool):=
  (List.range T).any (fun s=>decide (id_ s=gate) && (if s=row then false else digit s))
def replacement (c : Fin g→Bool) (digit : ℕ→Bool) (row : ℕ) (j : Fin g):Option Bool:=
  if h:c j=true then let s:=(SelectedIndex.index c ⟨j,h⟩).val;if s=row then none else some (digit s) else none

theorem aggregated (c : Fin g→Bool) (j : Fin g) (row : ℕ) (digit : ℕ→Bool):
    aggregate (SelectedIndex.count c) (name c) row j.val digit=(replacement c digit row j).getD false:=by
  apply Bool.eq_iff_iff.mpr
  simp only [aggregate,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  by_cases pos:c j=true
  · let q:Sel c:=⟨j,pos⟩;let t:=(SelectedIndex.index c q).val
    have unique_ (s : ℕ) (hs:s<SelectedIndex.count c):name c s=j.val↔s=t:=by
      have u:=unique c ⟨s,hs⟩ q
      change name c s=j.val↔_ at u
      exact u.trans Fin.ext_iff
    have valid:t<SelectedIndex.count c:=(SelectedIndex.index c q).isLt
    rw [replacement,dif_pos pos];change _↔(if t=row then none else some (digit t)).getD false=true
    constructor
    · rintro ⟨s,hs,addr,val_⟩;have eq: s=t:=(unique_ _ hs).mp addr;subst s
      by_cases h:t=row
      · simp [h] at val_
      · simpa only [if_neg h,Option.getD_some] using val_
    · intro h;refine ⟨t,valid,(unique_ _ valid).mpr rfl,?_⟩
      by_cases same:t=row
      · simp [same] at h
      · simpa only [if_neg same,Option.getD_some] using h
  · rw [replacement,dif_neg pos]
    simp only [Option.getD_none,Bool.false_eq_true,iff_false]
    rintro ⟨s,hs,addr,_⟩;exact pos ((marked c j).mp ⟨⟨s,hs⟩,addr⟩)

theorem active (c : Fin g→Bool) (j : Fin g) (row : ℕ) (digit : ℕ→Bool):
    aggregate (SelectedIndex.count c) (name c) row j.val (fun _=>true)=(replacement c digit row j).isSome:=by
  rw [aggregated,replacement,replacement];split
  · dsimp only;split <;>rfl
  · rfl

theorem originalMark (c : Fin g→Bool) (digit : ℕ→Bool):
    replacement c digit (SelectedIndex.count c)=full c (fun q=>digit (SelectedIndex.index c q).val):=by
  funext j;unfold replacement full;split
  · rename_i h;dsimp only
    rw [if_neg (Nat.ne_of_lt (SelectedIndex.index c ⟨j,h⟩).isLt)]
  · rfl
theorem probeMark (c : Fin g→Bool) (digit : ℕ→Bool) (q : Sel c):
    replacement c digit (SelectedIndex.index c q).val=restore (full c (fun z=>digit (SelectedIndex.index c z).val)) q.val:=by
  funext j;by_cases at_:j=q.val
  · subst j;simp [replacement,restore,q.property]
  · rw [restore,if_neg at_];unfold replacement full;split
    · rename_i hj;dsimp only
      have ne:(SelectedIndex.index c ⟨j,hj⟩).val≠(SelectedIndex.index c q).val:=by
        intro h;exact at_ (congrArg Subtype.val ((SelectedIndex.index c).injective (Fin.ext h)))
      rw [if_neg ne]
    · rfl

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.aggregated
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.probeMark
