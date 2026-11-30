import Paper7.CircuitLanguageExactWidthEnumerateMemory
import Paper7.CircuitLanguageExactWidthEnumerateFraming

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
open Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactOutput QuerySegments CompactMemory

def liveRow (N e w r j : Term k):Slot k:=
  framed (question N e w r).length j ((question N.up e.up w.up r.up).bit (last k))
def row_ (N e w r j : Term k):Slot k:=WitnessRows.before r e (liveRow N e w r j) skip

theorem record_row (N e w r j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (z : Word) (u : ℕ) {b : ℕ}
    (len:N.eval v=(source u z).length) (width_:w.eval v=u) (count:e.eval v=2^u)
    (H:Ready (NativeBinary.memory (source u z)) m (N.eval v) b):
    (row_ N e w r j).see v m=if r.eval v<2^u then
      (Scratch.Map.record (query z u (r.eval v)))[j.eval v]? else none:=by
  rw [row_,WitnessRows.before_value,count]
  by_cases active:r.eval v<2^u
  · simp only [if_pos active,liveRow]
    have fits:=question_value N e w r v m z u len width_ count active H
    apply framed_value _ _ _ v m _ fits.1
    intro i hi
    have fresh:=question_value N.up e.up w.up r.up (extend v i) m z u (by simpa only [Term.lifted] using len)
      (by simpa only [Term.lifted] using width_) (by simpa only [Term.lifted] using count)
      (by simpa only [Term.lifted] using active) (by simpa only [Term.lifted] using H)
    simpa only [Term.lifted,last_at] using fresh.2 (last k) (by simpa only [Term.lifted,last_at] using hi)
  · simp only [if_neg active,see_skip]

def cell_ (N r j : Term k):Slot k:=
  ExactWidth.Named.chosen N (ResidueHeaders.header (.constant 0) (last k))
    (ExactWidth.Named.chosen N.up (ResidueHeaders.header (afterSize (last k)).up (last (k+1)))
      (row_ N.up.up (last k).up (last (k+1)) r.up.up j.up.up))

theorem authored_cell (N r j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (u : ℕ) (tail : Word) {b : ℕ}
    (len:N.eval v=(source u (Fields.unary u++tail)).length) (H:Ready (NativeBinary.memory (source u (Fields.unary u++tail))) m (N.eval v) b):
    let z:=Fields.unary u++tail
    (cell_ N r j).see v m=if r.eval v<2^u then (Scratch.Map.record (query z u (r.eval v)))[j.eval v]? else none:=by
  let z:=Fields.unary u++tail
  let E:=2^u
  have total_:N.eval v=2*E+1+(u+1+tail.length):=by
    rw [len,source_parts,List.length_append,prefix_size];simp only [Fields.unary,List.length_append,List.length_replicate,List.length_singleton,E]
  have ref:=source_heads u tail
  have ehead:ResidueHeaders.Header m 0 E:=lift_header H (by unfold flagBase;omega) ref.1
  have whead:ResidueHeaders.Header m (2*E+1) u:=lift_header H (by unfold flagBase;omega) ref.2
  let V:=extend v E
  have a (p : ℕ) (_:p≤N.eval v):(ResidueHeaders.header (.constant 0) (last k)).value (extend v p) m=true↔p=E:=by
    rw [ResidueHeaders.header_iff,last_at];exact ⟨fun h=>WitnessShape.unique h ehead,fun eq=>eq ▸ ehead⟩
  have btest (p : ℕ) (_:p≤N.up.eval V):
      (ResidueHeaders.header (afterSize (last k)).up (last (k+1))).value (extend V p) m=true↔p=u:=by
    rw [ResidueHeaders.header_iff,last_at,Term.lifted]
    have pos:(afterSize (last k)).eval V=2*E+1:=by simp only [afterSize,Term.plus,Term.eval,Bin.eval,V,Term.times_value,last_at,Nat.mul_comm E 2]
    rw [pos];exact ⟨fun h=>WitnessShape.unique h whead,fun eq=>eq ▸ whead⟩
  rw [cell_,ExactWidth.Named.unique_choice N _ _ v m E (by omega) a,
    ExactWidth.Named.unique_choice N.up _ _ V m u (by simp only [V,Term.lifted];omega) btest]
  have proof:=record_row N.up.up (last k).up (last (k+1)) r.up.up j.up.up (extend V u) m z u
    (by simpa only [V,Term.lifted] using len) (last_at ..) (by simp only [V,Term.lifted,last_at,E])
    (by simpa only [V,Term.lifted] using H)
  simpa only [V,Term.lifted] using proof

end Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust.authored_cell

