import Paper7.NativeDfsFileParts

namespace Paper7.NativeDfsControl.Parts
open NativeBinary NativePhysicalSlots.Stream CircuitLanguages CircuitLanguages.Preparation Relativized
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
theorem Has.raise {s:Span k} {v:Fin k→ℕ} {m:ℤ→Bool} {N C:ℕ} {xs:List Bool}
    (h:Has s v m N xs) (larger:N≤C):Has s v m C xs:=⟨h.length_,h.room.trans larger,h.view_⟩

theorem unary_within {s:Span k} {v:Fin k→ℕ} {m:ℤ→Bool} {N n:ℕ} {xs:List Bool}
    (h:Has s v m N (Fields.unary n++xs)) (C U:ℕ) (more:N<C) (big:N<U) (p:Plan (k+1)):
    text_ U m C (tagged s p) v=text_ U m C p (extend v n) ∧ Has (rest s) (extend v n) m N xs:=by
  have small:s.start.eval v+s.size.eval v≤N:=h.length_ ▸ h.room
  have step_:=read_unary (h.raise more.le) U (by omega) (by omega) p
  have measured:consumed.eval (extend v n)=(Fields.unary n).length:=by
    change index.eval (extend v n)+1=_;rw [index_value,ResidueSegments.unary_length]
  exact ⟨step_.1,((h.lift n).split consumed measured).2⟩

theorem pair_within {s:Span k} {v:Fin k→ℕ} {m:ℤ→Bool} {N:ℕ} {x y:List Bool}
    (h:Has s v m N (Counter.Tagged.pairWord x y)) (C U:ℕ) (more:N<C) (big:N<U) (p:Plan (k+1)):
    text_ U m C (tagged s p) v=text_ U m C p (extend v x.length) ∧
    Has (first s) (extend v x.length) m N x ∧ Has (second s) (extend v x.length) m N y:=by
  obtain ⟨read_,tail⟩:=unary_within (show Has s v m N (Fields.unary x.length++(x++y)) from h) C U more big p
  exact ⟨read_,tail.split index (index_value ..)⟩
end Paper7.NativeDfsControl.Parts
#print axioms Paper7.NativeDfsControl.Parts.pair_within
