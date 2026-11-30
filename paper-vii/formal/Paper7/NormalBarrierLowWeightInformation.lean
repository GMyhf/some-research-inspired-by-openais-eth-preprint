import Paper7.NormalBarrierLowWeightCircuit
import Paper7.NormalBarrierDegreeQueries
import Paper7.CircuitFeedbackCandidateSets
import Paper7.CircuitLanguageExactWidthSharpMass

namespace Paper7.NormalBarrier.LowWeight
open CircuitEncoding Physical

theorem original_order (n d:ℕ):states n d=CircuitBlocks.Feedback.Successor.order n d:=by
  induction n generalizing d with
  | zero=>rfl
  | succ n ih=>cases d with
    | zero=>rfl
    | succ d=>simp only [states,CircuitBlocks.Feedback.Successor.order,ih]

theorem listed (w d:ℕ) (xs:List Bool):xs∈states w d ↔ xs.length=w ∧ xs.count true≤d:=by
  rw [original_order,CircuitBlocks.Feedback.Successor.word_iff]

theorem unique_states (w d:ℕ):(states w d).Nodup:=by
  induction w generalizing d with
  | zero=>simp [states]
  | succ w ih=>cases d with
    | zero=>simp [states]
    | succ d=>
      apply List.Nodup.append ((ih (d+1)).map_on (by intro _ _ _ _ eq;exact List.cons.inj eq |>.2))
        ((ih d).map_on (by intro _ _ _ _ eq;exact List.cons.inj eq |>.2))
      intro a left right
      obtain ⟨q,_,rfl⟩:=List.mem_map.mp left
      obtain ⟨p,_,no⟩:=List.mem_map.mp right
      exact Bool.noConfusion (List.cons.inj no).1

def indicator (A:Finset (Fin w)):Fin w→Bool:=fun i=>decide (i∈A)
def asList (A:Finset (Fin w)):=List.ofFn (indicator A)
theorem indicator_at (A:Finset (Fin w)) (i:Fin w):bit (asList A) i.val=indicator A i:=by
  simp [asList,bit]
theorem cardinal (A:Finset (Fin w)):(asList A).count true=A.card:=by
  let xs:=asList A
  have size_:xs.length=w:=List.length_ofFn
  have bytes:(List.range w).map (bit xs)=xs:=by
    apply List.ext_getElem (by simp [size_]);intro i h l
    simp only [List.getElem_map,List.getElem_range,bit,List.getElem?_eq_getElem l,Option.getD_some]
  change xs.count true=A.card
  rw [←bytes,CircuitLanguages.Preparation.CountCompiler.Sharp.entries_count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1;ext i;simp [xs,indicator_at,indicator]

def answer (C:Circuit (Fin w)) (d:ℕ):=(states w d).any (fun xs=>C.eval (inputs w xs))
def promised (C:Circuit (Fin w)) (d:ℕ):=degreeClass d (fun A=>C.eval (indicator A))

theorem exact_degree (C:Circuit (Fin w)) (d:ℕ) (degree:promised C d):
    answer C d=true ↔ ∃x:Fin w→Bool,C.eval x=true:=by
  obtain ⟨c,low,eval_⟩:=degree
  constructor
  · intro yes;obtain ⟨xs,_,hit⟩:=List.any_eq_true.mp yes;exact ⟨_,hit⟩
  · rintro ⟨x,accepted⟩
    let X:=Finset.univ.filter (fun i=>x i=true)
    have data_:indicator X=x:=by funext i;simp [X,indicator]
    have f (A:Finset (Fin w)):C.eval (indicator A)=decide (anf c A≠0):=congrFun eval_ A
    have nonzero:anf c X≠0:=by apply of_decide_eq_true;rw [←f X,data_];exact accepted
    obtain ⟨A,small,alive⟩:=(degree_ball d c low).mp ⟨X,nonzero⟩
    apply List.any_eq_true.mpr
    refine ⟨asList A,(listed w d _).mpr ⟨List.length_ofFn,(cardinal A).trans_le small⟩,?_⟩
    have io:inputs w (asList A)=indicator A:=funext (indicator_at A)
    rw [io,f];exact decide_eq_true alive

end Paper7.NormalBarrier.LowWeight
#print axioms Paper7.NormalBarrier.LowWeight.exact_degree
#print axioms Paper7.NormalBarrier.LowWeight.unique_states

