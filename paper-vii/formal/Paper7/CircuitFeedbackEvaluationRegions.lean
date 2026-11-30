import Paper7.CircuitFeedbackEvaluationOwners
import Paper7.CircuitFeedbackEvaluationTrace

namespace Paper7.CircuitBlocks.Feedback.Evaluation
open Boundary Boundary.Source Matrix

def region (w g b:ℕ):Option (Signal w g):=if h:b<w+g then some (unrank ⟨b,h⟩) else none
theorem region_at (s:Signal w g):region w g (addr s)=some s:=by simp [region,addr_lt,unrank_addr]
theorem region_last (w g:ℕ):region w g (w+g)=none:=by simp [region]
def regionOrder:Option (Signal w g)≃Fin (w+g+1) where
  toFun
    | none=>⟨w+g,Nat.lt_succ_self _⟩
    | some s=>⟨addr s,Nat.lt_succ_of_lt (addr_lt s)⟩
  invFun b:=region w g b.val
  left_inv b:=by cases b with | none=>exact region_last .. | some s=>exact region_at s
  right_inv b:=by
    apply Fin.ext;by_cases low:b.val<w+g
    · simp [region,low,addr_unrank]
    · have high:b.val=w+g:=by have:=b.isLt;omega
      simp [region,high]

def nameBit (u:ℕ) (lab:ℕ→ℕ→Bool) (i b:ℕ):Bool:=if b=u then false else lab i b
theorem name_value (p:Graph w g) (X:Cut w g) (s:Signal w g) (b:Fin (w+g+1)):
    nameBit (w+g) (firstIn (nameConnection p X)) (addr s) b.val=decide (label p X s=region w g b.val):=by
  by_cases low:b.val<w+g
  · let q:=unrank (w:=w) (g:=g) ⟨b.val,low⟩;have ix:addr q=b.val:=addr_unrank _
    have reg:region w g b.val=some q:=by rw [←ix];exact region_at q
    rw [nameBit,if_neg (Nat.ne_of_lt low),reg,←ix];exact first_label p X s q
  · have eq:b.val=w+g:=by have:=b.isLt;omega
    obtain ⟨q,yes⟩:=label_exists p X s;simp [eq,nameBit,region_last,yes]

def live (w:ℕ) (used:ℕ→ℕ→Bool) (cut:ℕ→Bool) (j i:ℕ):Bool:=touches w used j i && !cut i
def gateBit (w u:ℕ) (used:ℕ→ℕ→Bool) (cut:ℕ→Bool) (lab:ℕ→ℕ→Bool) (j b:ℕ):Bool:=
  if b=u then !(List.range u).any (live w used cut j)
  else (List.range u).any (fun i=>live w used cut j i && nameBit u lab i b)
theorem live_iff (p:Graph w g) (X:Cut w g) (j:Fin g) (s:Signal w g):
    live w (valueAt p) (encodedCut X) j.val (addr s)=true↔s∈scope p j ∧ X s=false:=by
  simp only [live,Bool.and_eq_true,touches_scope,encoded,Bool.not_eq_true']
theorem gate_value (p:Graph w g) (X:Cut w g) (j:Fin g) (b:Fin (w+g+1)):
    gateBit w (w+g) (valueAt p) (encodedCut X) (firstIn (nameConnection p X)) j.val b.val=owned p X (region w g b.val) j:=by
  apply Bool.eq_iff_iff.mpr;simp only [owned,decide_eq_true_eq]
  let u:=w+g;let open_:=live w (valueAt p) (encodedCut X) j.val
  by_cases last_:b.val=w+g
  · rw [gateBit,if_pos last_,last_,region_last,gate_none]
    simp only [Bool.not_eq_true',List.any_eq_false,List.mem_range]
    constructor
    · intro all_ s hs;cases hx:X s with
      | true=>rfl
      | false=>exact (all_ (addr s) (addr_lt s) ((live_iff ..).mpr ⟨hs,hx⟩)).elim
    · intro all_ i hi hit;let s:=unrank (w:=w) (g:=g) ⟨i,hi⟩;have eq:addr s=i:=addr_unrank _
      rw [←eq,live_iff] at hit;exact Bool.noConfusion (hit.2.symm.trans (all_ s hit.1))
  · have ix:b.val<w+g:=by have:=b.isLt;omega
    let q:=unrank (w:=w) (g:=g) ⟨b.val,ix⟩;have reg:region w g b.val=some q:=dif_pos ix
    rw [gateBit,if_neg last_,reg,gate_some]
    simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true]
    constructor
    · rintro ⟨i,hi,open_,own⟩;let s:=unrank (w:=w) (g:=g) ⟨i,hi⟩;have eq:addr s=i:=addr_unrank _
      rw [←eq,live_iff] at open_;rw [←eq,name_value,reg,decide_eq_true_eq] at own;exact ⟨s,open_.1,open_.2,own⟩
    · rintro ⟨s,member,free_,own⟩;refine ⟨addr s,addr_lt s,(live_iff ..).mpr ⟨member,free_⟩,?_⟩;rw [name_value,reg,own];exact decide_eq_true rfl

end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.regionOrder
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.gate_value

