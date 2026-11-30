import Paper7.CircuitOracleWitnessTokenSource
import Paper7.CircuitOracleWitnessScript

namespace Paper7.CircuitLanguages.Relativized.WitnessTokens
open WitnessSearch WitnessShape Gates

def yesAt (xs : Word) (j : ℕ):Prop:=(xs[j]?).getD false=true
theorem blank (n i : ℕ):¬yesAt (List.replicate n false) i:=by simp only [yesAt,List.getElem?_replicate];split <;>decide
theorem tiled (c : Circuit w) (n i : ℕ) (end_ : ℕ):
    yesAt ((List.replicate n (rowFlags c)).flatten++List.replicate end_ false) i ↔ ∃j<n,i=j*span c+5:=by
  induction n generalizing i with
  | zero=>simpa [yesAt] using blank end_ i
  | succ n ih=>
    rw [List.replicate_succ,List.flatten_cons,List.append_assoc]
    by_cases low:i<span c
    · rw [yesAt,List.getElem?_append_left (by simpa only [block_size] using low),each_flag]
      constructor
      · intro h;exact ⟨0,by omega,by simpa using h⟩
      · rintro ⟨j,_,eq⟩
        cases j with
        | zero=>simpa using eq
        | succ j=>rw [Nat.succ_mul] at eq;omega
    · change (((rowFlags c)++_)[i]?).getD false=true ↔ _
      rw [List.getElem?_append_right (by rw [block_size];omega),block_size]
      change yesAt _ (i-span c) ↔ _
      rw [ih]
      have gt:5<span c:=by unfold span;omega
      constructor
      · rintro ⟨j,h,eq⟩;exact ⟨j+1,by omega,by rw [Nat.succ_mul];omega⟩
      · rintro ⟨j,h,eq⟩;cases j with
        | zero=>rw [Nat.zero_mul,Nat.zero_add] at eq;omega
        | succ j=>exact ⟨j,by omega,by rw [Nat.succ_mul] at eq;omega⟩

theorem flag_at (e : ℕ→ℕ) (c : Circuit w) (i : ℕ):yesAt (flags (script e c)) i↔WitnessFlags.IsFlag c i:=by
  rw [pattern]
  by_cases below:i<(preamble c).length
  · rw [yesAt,List.getElem?_append_left (by simpa using below),List.getElem?_replicate_of_lt below]
    simp only [Option.getD_some,Bool.false_eq_true]
    refine ⟨False.elim,?_⟩;rintro ⟨j,h⟩;omega
  · rw [yesAt,List.getElem?_append_right (by simp;omega),List.length_replicate]
    change yesAt _ (i-(preamble c).length)↔_
    rw [tiled]
    constructor
    · rintro ⟨j,h,eq⟩;exact ⟨⟨j,h⟩,by change i=(preamble c).length+j*span c+5;omega⟩
    · rintro ⟨j,h⟩;exact ⟨j.val,j.isLt,by omega⟩

set_option maxHeartbeats 1000000 in
theorem mask_file (e : ℕ→ℕ) (c : Circuit w):
    WitnessScript.mask c (WitnessSearch.address e c []).length=flags (script e c):=by
  apply List.ext_getElem
  · simp only [WitnessScript.mask,List.length_map,List.length_range,flags_length,full_size]
  · intro i hi hj
    simp only [WitnessScript.mask,List.getElem_map,List.getElem_range]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,←flag_at e c i];simp only [yesAt,List.getElem?_eq_getElem hj,Option.getD_some]

end Paper7.CircuitLanguages.Relativized.WitnessTokens
#print axioms Paper7.CircuitLanguages.Relativized.WitnessTokens.mask_file
