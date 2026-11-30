import Paper7.CircuitLanguageExactWidthNamedLayout

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open Relativized NativeBoolean WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactOutput QuerySegments
open CircuitEncoding.Code

def back (n i : Term k):=(n.minus (.constant 1)).minus i
def seeds (w : Term k):=(w.plus (.constant 1)).times (.constant 18)
def operations (N w B : Term k):WitnessRows.Plan k:=⟨N,fun i j=>entry N B w (back N i) j⟩
def seedRows (N w B : Term k):WitnessRows.Plan k:=⟨seeds w,fun i j=>seedSlot N B (back (seeds w) i) j⟩
def blanks (N B : Term k):WitnessRows.Plan k:=⟨N,fun i j=>blankSlot N B i j⟩
def layout_ (N w B : Term k):WitnessRows.Plan k:=WitnessRows.append (WitnessRows.one (heading N B w))
  (WitnessRows.append (operations N w B) (WitnessRows.append (seedRows N w B)
  (WitnessRows.append (blanks N B) (WitnessRows.one (WitnessFields.number (capacity N) B w)))))

theorem operations_fit (N w B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (h:Known D N w B v m):
    WitnessRows.Fits (operations N w B) v m ((List.range (fileLength D)).reverse.map (opRow D (B.eval v))):=by
  refine ⟨by simpa only [operations,List.length_map,List.length_reverse,List.length_range] using h.size_,?_⟩
  intro i j hi
  have small:(back N i).eval v≤N.eval v:=by change N.eval v-1-i.eval v≤_;omega
  have result:=entry_value N B w (back N i) j v m h small
  simp only [operations,List.getElem_map,List.getElem_reverse,List.length_range,List.getElem_range]
  rw [result]
  have eq:(back N i).eval v=fileLength D-1-i.eval v:=by change N.eval v-1-i.eval v=_;rw [h.size_]
  rw [eq,opRow]
  cases at_ D.write (fileLength D-1-i.eval v) <;>rfl

theorem seeds_fit (N w B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (h:Known D N w B v m):
    WitnessRows.Fits (seedRows N w B) v m ((List.range (base D.inputs)).reverse.map (primaryBytes (B.eval v) D.inputs)):=by
  have n:(seeds w).eval v=base D.inputs:=by rw [seeds,Term.times_value];change (w.eval v+1)*18=18*(D.inputs+1);rw [h.inputs_,Nat.mul_comm]
  refine ⟨by simp only [seedRows,n,List.length_map,List.length_reverse,List.length_range],?_⟩
  intro i j hi
  have pos:i.eval v<base D.inputs:=by simpa only [List.length_map,List.length_reverse,List.length_range] using hi
  have eq:(back (seeds w) i).eval v=base D.inputs-1-i.eval v:=by change (seeds w).eval v-1-i.eval v=_;rw [n]
  have bound:(back (seeds w) i).eval v<base D.inputs:=by rw [eq];omega
  simp only [seedRows,List.getElem_map,List.getElem_reverse,List.length_range,List.getElem_range,seed_slot N w B _ _ v m h bound,eq]

theorem blanks_fit (N w B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (h:Known D N w B v m):
    WitnessRows.Fits (blanks N B) v m ((List.range (fileLength D)).map (blankRow D (B.eval v))):=by
  refine ⟨by simpa only [blanks,List.length_map,List.length_range] using h.size_,?_⟩
  intro i j hi
  have bound:i.eval v≤N.eval v:=by rw [h.size_];exact (show i.eval v<fileLength D by simpa only [List.length_map,List.length_range] using hi).le
  rw [List.getElem_map,List.getElem_range];exact blank_slot N w B i j v m h bound

theorem full_layout (N w B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (h:Known D N w B v m):
    WitnessRows.Fits (layout_ N w B) v m (parts D (B.eval v)):=by
  have out:=numeral h w (by rw [h.inputs_];omega)
  rw [h.inputs_] at out
  exact WitnessRows.appended (WitnessRows.single _ _ _ _ (head_value h))
    (WitnessRows.appended (operations_fit N w B v m h) (WitnessRows.appended (seeds_fit N w B v m h)
    (WitnessRows.appended (blanks_fit N w B v m h) (WitnessRows.single _ _ _ _ out))))

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.full_layout
