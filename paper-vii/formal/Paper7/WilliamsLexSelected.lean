import Paper7.WilliamsLexOracle

noncomputable section
namespace Paper7.WilliamsLex
open WilliamsTableau WilliamsHierarchy CircuitWilliams.LexPrefix
theorem chosen_bit (A:Word→Bool) (h:Word) (n:ℕ) (pre:Word) (i:ℕ) (fit:i<n):
    choice A i (h++pre)=(finish (fun u=>A (h++u)) n pre)[i]'(by rw [(sizes ..).1];exact fit):=by
  induction n generalizing pre i with
  | zero=>omega
  | succ n ih=>
    have bit_:digit A (h++pre)=bit (fun u=>A (h++u)) pre:=by simp [digit,bit,question,List.append_assoc]
    cases i with
    | zero=>exact bit_
    | succ i=>
      simp only [choice,finish,List.getElem_cons_succ,bit_,List.append_assoc]
      exact ih _ i (by omega)
theorem chosen_table (A:Word→Bool) (h:Word) (n:ℕ):
    List.ofFn (fun i:Fin n=>choice A i.val h)=finish (fun u=>A (h++u)) n []:=by
  apply List.ext_getElem (by simp only [List.length_ofFn,(sizes ..).1])
  intro j inside _;rw [List.getElem_ofFn]
  simpa only [List.append_nil] using chosen_bit A h n [] j (by simpa using inside)
def selector (p:WilliamsHierarchy.Program) (A:Word→Bool) (I:Instance):Wire p I.h I.d:=
  fun y=>choice A (FiniteThreshold.number y) (header (capacity p I) I.exponent I.x)
theorem selects (p:WilliamsHierarchy.Program):∃A:Word→Bool,
    ReductionLanguages.NP (fun x=>A (List.ofFn x.2)=true) ∧ ∀I:Instance,
    p.acceptsWithin (CircuitLanguages.Fields.word I.x) I.T→Valid (CircuitLanguages.Fields.word I.x)
      (decodeTable I.time_room (selector p A I)):=by
  obtain ⟨V,law⟩:=viability p;refine ⟨oracle V,oracle_np V,?_⟩;intro I yes_
  let N:=capacity p I;let head:=header N I.exponent I.x;let A:=oracle V
  obtain ⟨_,complete_⟩:=WilliamsTableau.complete p (CircuitLanguages.Fields.word I.x) I.exponent
  obtain ⟨S,valid⟩:=complete_.mpr yes_
  let table:=fun i:Fin N=>S (FiniteThreshold.digits (span p I) i.val)
  have back:(fun y:Fin (span p I)→Bool=>table ⟨FiniteThreshold.number y,FiniteThreshold.number_lt y⟩)=S:=by
    funext y;apply congrArg S;apply FiniteThreshold.number_injective
    exact FiniteThreshold.number_digits _ _ (FiniteThreshold.number_lt y)
  have ok:Viable (acceptable p I) N []:=by
    refine ⟨List.ofFn table,by simp only [List.length_nil,List.length_ofFn,Nat.zero_add],table,rfl,?_⟩
    exact Eq.mpr (congrArg (fun Z:Wire p I.h I.d=>Valid (CircuitLanguages.Fields.word I.x) (decodeTable I.time_room Z)) back) valid
  obtain ⟨f,eq_,valid_⟩:=(selected (law I) N [] (Nat.zero_add N) ok).1
  have arr: f=(fun j:Fin N=>choice A j.val head):=by
    apply List.ofFn_injective
    rw [chosen_table];exact eq_
  have pick_: (fun y:Fin (span p I)→Bool=>f ⟨FiniteThreshold.number y,FiniteThreshold.number_lt y⟩)=selector p A I:=by rw [arr];rfl
  exact Eq.mp (congrArg (fun Z:Wire p I.h I.d=>Valid (CircuitLanguages.Fields.word I.x) (decodeTable I.time_room Z)) pick_) valid_
end Paper7.WilliamsLex
#print axioms Paper7.WilliamsLex.selects
