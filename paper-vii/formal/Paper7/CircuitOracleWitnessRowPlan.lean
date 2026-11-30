import Paper7.CircuitOracleWitnessFields
import Paper7.CircuitOracleCompactSlot
import Paper7.CircuitOracleQuerySegmentGrid

namespace Paper7.CircuitLanguages.Relativized.WitnessRows
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactOutput

def slot (f : WitnessFields.Field d) (j : Term d):Slot d:=
  ⟨QuerySegments.before j f.length (.fixed true) (.fixed false),f.bit j⟩
def before (i n : Term d) (yes no : Slot d):Slot d:=
  CompactOutput.branch (n.minus i) (.constant 0) no yes

theorem slot_value (f : WitnessFields.Field d) (xs : Word) (v : Fin d→ℕ) (m : ℤ→Bool) (h:WitnessFields.Fits f v m xs) (j : Term d):
    (slot f j).see v m=xs[j.eval v]?:=by
  rw [slot,Slot.see,QuerySegments.before_value,h.1]
  by_cases low:j.eval v<xs.length
  · rw [if_pos low,List.getElem?_eq_getElem low];exact congrArg some (h.2 j low)
  · rw [if_neg low,List.getElem?_eq_none (by omega)];rfl

theorem before_value (i n : Term d) (yes no : Slot d) (v : Fin d→ℕ) (m : ℤ→Bool):
    (before i n yes no).see v m=if i.eval v<n.eval v then yes.see v m else no.see v m:=by
  rw [before,see_branch];change (if n.eval v-i.eval v=0 then _ else _)=_;split_ifs <;>first | rfl | omega

structure Plan (d : ℕ) where
  length : Term d
  emit : Term d→Term d→Slot d

def Fits (p : Plan d) (v : Fin d→ℕ) (m : ℤ→Bool) (rows : List Word):Prop:=
  p.length.eval v=rows.length ∧ ∀(i j : Term d) (h:i.eval v<rows.length),(p.emit i j).see v m=(rows[i.eval v])[j.eval v]?

def append (a b : Plan d):Plan d:=
  ⟨a.length.plus b.length,fun i j=>before i a.length (a.emit i j) (b.emit (i.minus a.length) j)⟩
def one (f : WitnessFields.Field d):Plan d:=⟨.constant 1,fun _ j=>slot f j⟩
def many (n : Term d) (f : Term d→WitnessFields.Field d):Plan d:=⟨n,fun i j=>slot (f i) j⟩
def closed (p : Plan d) (i j : Term d):=before i p.length (p.emit i j) skip

theorem appended {a b : Plan d} {v : Fin d→ℕ} {m : ℤ→Bool} {xs ys : List Word}
    (l:Fits a v m xs) (r:Fits b v m ys):Fits (append a b) v m (xs++ys):=by
  refine ⟨?_,?_⟩
  · simp only [append,Term.plus,Term.eval,Bin.eval,l.1,r.1,List.length_append]
  · intro i j fit
    rw [append,before_value,l.1]
    by_cases low:i.eval v<xs.length
    · rw [if_pos low,l.2 i j low,List.getElem_append_left low]
    · have idx:(i.minus a.length).eval v=i.eval v-xs.length:=by change i.eval v-a.length.eval v=_;rw [l.1]
      have within:(i.minus a.length).eval v<ys.length:=by simp only [List.length_append] at fit;rw [idx];omega
      rw [if_neg low,r.2 _ j within,List.getElem_append_right (by omega)]
      simp only [idx]

theorem single (f : WitnessFields.Field d) (xs : Word) (v : Fin d→ℕ) (m : ℤ→Bool) (h:WitnessFields.Fits f v m xs):
    Fits (one f) v m [xs]:=by
  refine ⟨rfl,?_⟩;intro i j hi
  have z:i.eval v=0:=by simp at hi;exact hi
  simp only [one,slot_value f xs v m h,z,List.getElem_cons_zero]

theorem repeated (n : Term d) (f : Term d→WitnessFields.Field d) (xs : Fin (n.eval v)→Word) (m : ℤ→Bool)
    (ok:∀i : Term d,∀h:i.eval v<n.eval v,WitnessFields.Fits (f i) v m (xs ⟨i.eval v,h⟩)):
    Fits (many n f) v m (List.ofFn xs):=by
  refine ⟨List.length_ofFn.symm,?_⟩;intro i j h
  have low:i.eval v<n.eval v:=by simpa only [List.length_ofFn] using h
  simp only [many,slot_value _ _ _ _ (ok i low),List.getElem_ofFn]

theorem closed_value (p : Plan d) (xs : List Word) (v : Fin d→ℕ) (m : ℤ→Bool) (h:Fits p v m xs) (i j : Term d):
    (closed p i j).see v m=(xs[i.eval v]?).bind (fun s=>s[j.eval v]?):=by
  rw [closed,before_value,h.1]
  by_cases low:i.eval v<xs.length
  · rw [if_pos low,List.getElem?_eq_getElem low];exact h.2 i j low
  · rw [if_neg low,List.getElem?_eq_none (by omega)];rfl

theorem collect (xs : List Word) (R H : ℕ) (r:xs.length≤R) (h:∀s∈xs,s.length≤H):
    (List.range R).flatMap (fun i=>(List.range H).filterMap (fun j=>(xs[i]?).bind (fun s=>s[j]?)))=xs.flatten:=by
  induction xs generalizing R with
  | nil=>simp
  | cons s rest ih=>
    cases R with
    | zero=>simp at r
    | succ R=>
      rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
      change (List.range H).filterMap (fun j=>s[j]?)++(List.range R).flatMap (fun i=>(List.range H).filterMap (fun j=>(rest[i]?).bind (fun a=>a[j]?)))=_
      rw [QuerySegments.filter_slots s H (h s (List.mem_cons_self ..)),ih R (by simpa using r) (fun a ha=>h a (List.mem_cons_of_mem _ ha)),List.flatten_cons]

end Paper7.CircuitLanguages.Relativized.WitnessRows
#print axioms Paper7.CircuitLanguages.Relativized.WitnessRows.collect

