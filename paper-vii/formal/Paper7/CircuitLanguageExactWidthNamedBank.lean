import Paper7.CircuitLanguageExactWidthNamedRecords

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open NativeBoolean Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactOutput QuerySegments
def slotIndex (j : ℕ):=j/18-1

theorem anchor (w j : ℕ) (low:j<18):source w j=none:=by
  unfold source
  apply List.getElem?_eq_none
  rw [input_ports_length];unfold base;omega
theorem seed_primary (w j : ℕ) (above:18≤j) (below:j<base w):
    source w j=some ⟨slotIndex j,by unfold slotIndex base at *;omega⟩:=by
  let q:=(base w-1-j)/18
  have lo:q<w:=by unfold q base at *;omega
  unfold source
  rw [List.getElem?_eq_getElem (show q<(inputPorts w).length from (input_ports_length w).symm ▸ lo)]
  simp only [inputPorts,List.getElem_ofFn,Option.some.injEq]
  apply Fin.ext
  change w-((base w-1-j)/18+1)=j/18-1
  unfold base at *;omega

def owner (j u : Term k):Formula k:=Formula.binary (· && ·)
  (CompactMemory.atLeast j ((u.plus (.constant 1)).times (.constant 18)) (.fixed true))
  (CompactMemory.atLeast (((u.plus (.constant 2)).times (.constant 18)).minus (.constant 1)) j (.fixed true))
theorem owner_iff (j u : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (above:18≤j.eval v):
    (owner j u).value v m=true↔u.eval v=slotIndex (j.eval v):=by
  rw [owner,Formula.binary_value,Bool.and_eq_true,CompactMemory.atLeast_value,CompactMemory.atLeast_value]
  simp only [Term.minus,Term.plus,Term.eval,Bin.eval,Term.times_value]
  change (((u.eval v+1)*18≤j.eval v ∧ true=true) ∧ (j.eval v≤(u.eval v+2)*18-1 ∧ true=true))↔_
  simp only [and_true,slotIndex];omega
def seedSlot (N B j col : Term k):Slot k:=WitnessRows.before j (.constant 18) (WitnessRows.slot (literalField N B false) col)
  (chosen N (owner j.up (last k)) (WitnessRows.slot (unaryField N.up B.up (last k)) col.up))
theorem seed_slot (N w B j col : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (h:Known D N w B v m)
    (b:j.eval v<base D.inputs):
    (seedSlot N B j col).see v m=(primaryBytes (B.eval v) D.inputs (j.eval v))[col.eval v]?:=by
  rw [seedSlot,WitnessRows.before_value]
  simp only [Term.eval]
  by_cases low:j.eval v<18
  · rw [if_pos low,primaryBytes,anchor _ _ low]
    exact WitnessRows.slot_value _ _ _ _ (literal_value h false) col
  · let a:=slotIndex (j.eval v)
    have above:18≤j.eval v:=Nat.le_of_not_gt low
    have aw:a<D.inputs:=by unfold a slotIndex base at *;omega
    have bound:a≤N.eval v:=h.size_ ▸ aw.le.trans (source_bound D)
    have pick_ (q : ℕ) (_:q≤N.eval v):(owner j.up (last k)).value (extend v q) m=true↔q=a:=by
      simpa only [Term.lifted,last_at,a] using owner_iff j.up (last k) (extend v q) m (by simpa only [Term.lifted] using above)
    rw [if_neg low,unique_choice N _ _ v m a bound pick_,primaryBytes,seed_primary _ _ above b]
    have h_:=unary_value (h.lift a) (last k) (by simpa only [last_at] using aw)
    simpa only [Term.lifted,last_at,a] using WitnessRows.slot_value _ _ _ _ h_ col.up

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.seed_slot
