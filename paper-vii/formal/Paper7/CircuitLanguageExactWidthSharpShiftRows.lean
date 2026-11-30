import Paper7.CircuitLanguageExactWidthSharpShiftFormat
import Paper7.CircuitLanguageExactWidthCNFPrinter

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift
open Relativized CircuitEncoding WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open CompactMemory CompactOutput GateCNF WitnessFields QuerySegments

def leftAt (a : Term k):=a.plus (.constant 1)
def rightAt (a : Term k):=(leftAt a).plus a
def numberAt (a b : Term k):=(leftAt a).plus (leftAt b)
def smallAt (a b : Term k):=(leftAt a).plus (rightAt b)
def bitsAt (a b d : Term k):=(numberAt a b).plus (leftAt d)

theorem left_val (a : Term k) (v : Fin k→ℕ):(leftAt a).eval v=leftPos (a.eval v):=rfl
theorem right_val (a : Term k) (v : Fin k→ℕ):(rightAt a).eval v=rightPos (a.eval v):=rfl
theorem number_val (a b : Term k) (v : Fin k→ℕ):(numberAt a b).eval v=numberPos (a.eval v) (b.eval v):=rfl
theorem small_val (a b : Term k) (v : Fin k→ℕ):(smallAt a b).eval v=smallPos (a.eval v) (b.eval v):=rfl
theorem bits_val (a b d : Term k) (v : Fin k→ℕ):(bitsAt a b d).eval v=bitsPos (a.eval v) (b.eval v) (d.eval v):=rfl

def shaped (A B W U D : Term k):Field k:=
  append (append (fill ((leftAt U).minus D) false) (Exhaust.rawField (bitsAt A B D) D)) (fill (W.minus U) false)

theorem read_segment (pos size_ : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) {q : ℕ} (xs ys : Word)
    (H:Ready (NativeBinary.memory xs) m xs.length q) (part:Segment xs (pos.eval v) ys) (len:size_.eval v=ys.length):
    Fits (Exhaust.rawField pos size_) v m ys:=by
  refine ⟨len,?_⟩;intro i hi
  exact segment_on part H (i.eval v) hi

theorem shaped_value (A B W U D j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) {q : ℕ} (w u n : ℕ) (a b : Word)
    (H:Ready (NativeBinary.memory (packet w u n a b)) m (packet w u n a b).length q)
    (ha:A.eval v=(inner u n a).length) (hb:B.eval v=(Fields.natField n).length)
    (hw:W.eval v=w) (hu:U.eval v=u) (hd:D.eval v=Fields.width n):
    (WitnessRows.slot (shaped A B W U D) j).see v m=(payload w u n)[j.eval v]?:=by
  apply WitnessRows.slot_value
  have seg:= (locations w u n a b).2.2.2.2.2
  have raw:=read_segment (bitsAt A B D) D v m _ _ H (by simpa only [bits_val,ha,hb,hd] using seg) (by rw [hd,Code.field_length])
  have first:=filled ((leftAt U).minus D) false v m
  have last_:=filled (W.minus U) false v m
  change Fits _ _ _ (List.replicate (U.eval v+1-D.eval v) false) at first
  change Fits _ _ _ (List.replicate (W.eval v-U.eval v) false) at last_
  rw [hu,hd] at first;rw [hw,hu] at last_
  exact appended (appended first raw) last_

theorem observe (N pos : Term k) (item : Slot (k+1)) (v : Fin k→ℕ) (m : ℤ→Bool) {xs : Word} {q a : ℕ}
    (H:Ready (NativeBinary.memory xs) m xs.length q) (sz:N.eval v=xs.length) (part:Segment xs (pos.eval v) (Fields.unary a)):
    (selectHead N pos item).see v m=item.see (extend v a) m:=
  selected_head N pos item v m a (heading_at part H) (sz ▸ header_bound part)

def pickDigits (N A B W U j : Term k):Slot k:=
  selectHead N (numberAt A B) (WitnessRows.slot (shaped A.up B.up W.up U.up (last k)) j.up)

def pickCompact (N A B W j : Term k):Slot k:=
  selectHead N (smallAt A B) (pickDigits N.up A.up B.up W.up (last k) j.up)

def pickWidth (N A B j : Term k):Slot k:=
  selectHead N (rightAt A) (pickCompact N.up A.up B.up (last k) j.up)

def pickLength (N A j : Term k):Slot k:=
  selectHead N (leftAt A) (pickWidth N.up A.up (last k) j.up)

def pickBlobs (N j : Term k):Slot k:=
  selectHead N (.constant 0) (pickLength N.up (last k) j.up)

theorem viewDigits (N A B W U j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) {q : ℕ} (w u n : ℕ) (a b : Word)
    (H:Ready (NativeBinary.memory (packet w u n a b)) m (packet w u n a b).length q) (sz:N.eval v=(packet w u n a b).length)
    (ha:A.eval v=(inner u n a).length) (hb:B.eval v=(Fields.natField n).length) (hw:W.eval v=w) (hu:U.eval v=u) :
    (pickDigits N A B W U j).see v m=(payload w u n)[j.eval v]?:=by
  have part:= (locations w u n a b).2.2.2.2.1
  rw [pickDigits,observe N (numberAt A B) _ v m H sz (by simpa only [number_val,ha,hb] using part)]
  simpa only [Term.lifted] using shaped_value A.up B.up W.up U.up (last k) j.up (extend v (Fields.width n)) m w u n a b H (by simpa only [Term.lifted] using ha) (by simpa only [Term.lifted] using hb) (by simpa only [Term.lifted] using hw) (by simpa only [Term.lifted] using hu) (last_at ..)

theorem viewCompact (N A B W j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) {q : ℕ} (w u n : ℕ) (a b : Word)
    (H:Ready (NativeBinary.memory (packet w u n a b)) m (packet w u n a b).length q) (sz:N.eval v=(packet w u n a b).length)
    (ha:A.eval v=(inner u n a).length) (hb:B.eval v=(Fields.natField n).length) (hw:W.eval v=w) :
    (pickCompact N A B W j).see v m=(payload w u n)[j.eval v]?:=by
  have part:= (locations w u n a b).2.2.2.1
  rw [pickCompact,observe N (smallAt A B) _ v m H sz (by simpa only [small_val,ha,hb] using part)]
  simpa only [Term.lifted] using viewDigits N.up A.up B.up W.up (last k) j.up (extend v (u)) m w u n a b H (by simpa only [Term.lifted] using sz) (by simpa only [Term.lifted] using ha) (by simpa only [Term.lifted] using hb) (by simpa only [Term.lifted] using hw) (last_at ..)

theorem viewWidth (N A B j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) {q : ℕ} (w u n : ℕ) (a b : Word)
    (H:Ready (NativeBinary.memory (packet w u n a b)) m (packet w u n a b).length q) (sz:N.eval v=(packet w u n a b).length)
    (ha:A.eval v=(inner u n a).length) (hb:B.eval v=(Fields.natField n).length) :
    (pickWidth N A B j).see v m=(payload w u n)[j.eval v]?:=by
  have part:= (locations w u n a b).2.2.1
  rw [pickWidth,observe N (rightAt A) _ v m H sz (by simpa only [right_val,ha] using part)]
  simpa only [Term.lifted] using viewCompact N.up A.up B.up (last k) j.up (extend v (w)) m w u n a b H (by simpa only [Term.lifted] using sz) (by simpa only [Term.lifted] using ha) (by simpa only [Term.lifted] using hb) (last_at ..)

theorem viewLength (N A j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) {q : ℕ} (w u n : ℕ) (a b : Word)
    (H:Ready (NativeBinary.memory (packet w u n a b)) m (packet w u n a b).length q) (sz:N.eval v=(packet w u n a b).length)
    (ha:A.eval v=(inner u n a).length) :
    (pickLength N A j).see v m=(payload w u n)[j.eval v]?:=by
  have part:= (locations w u n a b).2.1
  rw [pickLength,observe N (leftAt A) _ v m H sz (by simpa only [left_val,ha] using part)]
  simpa only [Term.lifted] using viewWidth N.up A.up (last k) j.up (extend v ((Fields.natField n).length)) m w u n a b H (by simpa only [Term.lifted] using sz) (by simpa only [Term.lifted] using ha) (last_at ..)

theorem viewBlobs (N j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) {q : ℕ} (w u n : ℕ) (a b : Word)
    (H:Ready (NativeBinary.memory (packet w u n a b)) m (packet w u n a b).length q) (sz:N.eval v=(packet w u n a b).length)
     :
    (pickBlobs N j).see v m=(payload w u n)[j.eval v]?:=by
  have part:= (locations w u n a b).1
  rw [pickBlobs,observe N (.constant 0) _ v m H sz (by simpa only [Term.eval] using part)]
  simpa only [Term.lifted] using viewLength N.up (last k) j.up (extend v ((inner u n a).length)) m w u n a b H (by simpa only [Term.lifted] using sz) (last_at ..)

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift.viewBlobs

