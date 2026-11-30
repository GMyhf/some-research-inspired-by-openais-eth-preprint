import Paper7.CircuitLanguageResidueDeclared

/-! Decode a fixed-width binary predecessor from the actual input.
The test scans potential wire numbers using protected scratch memory
and reads the value of the uniquely named wire. Invalid addresses
return false. Every candidate comparison is a real Boolean program. -/
namespace Paper7.CircuitLanguages.Preparation.ExplicitAddress
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree ResidueVerdict

def locate (N a w limit b : Term k) (bit : Formula (k+1)):Family k:=
  let i:=ResidueSlices.index k
  let t:=next b.up
  any limit b (both t (ResidueDeclared.code N.up i a.up w.up t) (bit.source (next t)))

theorem unique (m p : ℕ) (f : ℕ→Bool):
    (List.range m).any (fun i=>decide (p=i) && f i)= (decide (p<m) && f p):=by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,rfl,h⟩;exact ⟨hi,h⟩
  · rintro ⟨hi,h⟩;exact ⟨p,hi,rfl,h⟩

def numeric (raw : ℤ→Bool) (a w : ℕ):=ResidueSlices.number raw a w
theorem actual (N a w limit b : Term k) (bit : Formula (k+1)) (v : Fin k→ℕ) (raw : ℤ→Bool)
    (fit : N.eval v≤b.eval v) (field : a.eval v+w.eval v≤N.eval v) (count : limit.eval v≤N.eval v)
    (safe : ∀i<limit.eval v,bit.safe (extend v i) (N.eval v)):
    let p:=numeric raw (a.eval v) (w.eval v)
    Works (N.eval v) (locate N a w limit b bit) b v raw (decide (p<limit.eval v) && bit.value (extend v p) raw):=by
  change Works _ _ _ _ _ (decide (numeric raw (a.eval v) (w.eval v)<limit.eval v) && _)
  rw [←unique (limit.eval v) (numeric raw (a.eval v) (w.eval v)) (fun i=>bit.value (extend v i) raw)]
  apply alternatives _ _ _ _ _ fit;intro i hi
  let v':=extend v i
  let t:=next b.up
  have room : N.eval v≤t.eval v':=by change _≤b.up.eval (extend v i)+1;rw [Term.lifted];omega
  apply conjunction _ t v' raw room
  · have res:=ResidueDeclared.result N.up (ResidueSlices.index k) a.up w.up t v' raw
    have fits : N.up.eval v'≤t.eval v':=(Term.lifted N v i) ▸ room
    simpa only [v',Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last] using
      res (by simpa only [v',Term.lifted] using field)
        (by simp only [v',Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last];omega) fits
  · exact formula _ bit (next t) v' raw (safe i hi) (room.trans (Nat.le_add_right ..))

end Paper7.CircuitLanguages.Preparation.ExplicitAddress
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitAddress.actual

