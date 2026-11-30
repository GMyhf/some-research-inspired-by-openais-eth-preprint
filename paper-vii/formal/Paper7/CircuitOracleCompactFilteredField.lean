import Paper7.CircuitOracleCompactCellView
import Paper7.FinitePrecisionUniversalBits

namespace Paper7.CircuitLanguages.Relativized.CompactOutput

def descending (b : ℕ) (f : ℕ→Bool):=List.ofFn (fun i : Fin b=>f (b-1-i.val))
theorem descending_succ (b : ℕ) (f : ℕ→Bool):descending (b+1) f=f b::descending b f:=by
  rw [descending,List.ofFn_succ];congr 1
  apply congrArg List.ofFn;funext i;congr 1;change b+1-1-(i.val+1)=b-1-i.val;omega

theorem selected (W b : ℕ) (f : ℕ→Bool):
    (List.range W).filterMap (fun j=>if W-1-j<b then some (f (W-1-j)) else none)=descending (min W b) f:=by
  induction W with
  | zero=>simp [descending]
  | succ W ih=>
    rw [List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
    have tail:(fun j=>if W+1-1-j<b then some (f (W+1-1-j)) else none)∘Nat.succ=(fun j=>if W-1-j<b then some (f (W-1-j)) else none):=by
      funext j;simp only [Function.comp_apply];rw [show W+1-1-j.succ=W-1-j by omega]
    rw [tail,ih];simp only [Nat.add_sub_cancel,Nat.sub_zero]
    by_cases lt:W<b
    · rw [if_pos lt,show min W b=W from Nat.min_eq_left lt.le,show min (W+1) b=W+1 from Nat.min_eq_left lt,descending_succ]
    · rw [if_neg lt,show min W b=b from Nat.min_eq_right (by omega),show min (W+1) b=b from Nat.min_eq_right (by omega)]

theorem field (W b a : ℕ) (room:b≤W) (fit:a<2^b):
    (List.range W).filterMap (fun j=>if W-1-j<b then some (a.testBit (W-1-j)) else none)=CircuitEncoding.Code.field b a:=by
  rw [selected,Nat.min_eq_right room];apply congrArg List.ofFn;funext i;exact (UniversalGenerator.digits_bit b a fit i).symm
theorem unary (W b : ℕ) (room:b≤W):
    (List.range W).filterMap (fun j=>if W-1-j<b then some true else none)=List.replicate b true:=by
  have eq:=selected W b (fun _=>true)
  rw [Nat.min_eq_right room] at eq;simpa [descending] using eq
theorem single (W : ℕ) (v : Bool) (pos:0<W):(List.range W).filterMap (fun j=>if j=0 then some v else none)=[v]:=by
  obtain ⟨W,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
  simp [Function.comp_def]

end Paper7.CircuitLanguages.Relativized.CompactOutput
#print axioms Paper7.CircuitLanguages.Relativized.CompactOutput.field


