import Paper7.CircuitOracleCompactCellView
import Paper7.CircuitOracleQuerySegments

namespace Paper7.CircuitLanguages.Relativized.WitnessFields
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactWords CompactMemory
open Counter.MarkScan Gates

structure Field (k : ℕ) where
  length : Term k
  bit : Term k→Formula k

def Fits (f : Field k) (v : Fin k→ℕ) (m : ℤ→Bool) (xs : Word):Prop:=
  f.length.eval v=xs.length ∧ ∀i : Term k,∀h:i.eval v<xs.length,(f.bit i).value v m=xs[i.eval v]

def lit (xs : Word):Field d:=⟨.constant xs.length,QuerySegments.literal xs⟩
def fill (n : Term d) (b : Bool):Field d:=⟨n,fun _=>.fixed b⟩
def append (a b : Field d):Field d:=⟨a.length.plus b.length,fun i=>QuerySegments.before i a.length (a.bit i) (b.bit (i.minus a.length))⟩
def number (N n q : Term d):Field d:=
  ⟨n,fun j=>(publicWord N q).bit ((n.minus (.constant 1)).minus j)⟩
def data (p n : Term d):Field d:=⟨n,fun j=>readLane (p.plus j) 2⟩

theorem literal (xs : Word) (v : Fin d→ℕ) (m : ℤ→Bool):Fits (lit xs) v m xs:=by
  refine ⟨rfl,?_⟩;intro i hi
  simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using QuerySegments.lit_value xs i v m

theorem filled (n : Term d) (b : Bool) (v : Fin d→ℕ) (m : ℤ→Bool):Fits (fill n b) v m (List.replicate (n.eval v) b):=by
  exact ⟨List.length_replicate.symm,fun i h=>(List.getElem_replicate ..).symm⟩

theorem appended {v : Fin d→ℕ} {m : ℤ→Bool} {a b : Field d} {xs ys : Word} (left:Fits a v m xs) (right:Fits b v m ys):
    Fits (append a b) v m (xs++ys):=by
  refine ⟨?_,?_⟩
  · simp only [append,Term.plus,Term.eval,Bin.eval,left.1,right.1,List.length_append]
  · intro i hit
    rw [append,QuerySegments.before_value,left.1]
    by_cases small:i.eval v<xs.length
    · rw [if_pos small,left.2 i small,List.getElem_append_left small]
    · rw [if_neg small,List.getElem_append_right (by omega)]
      have idx:(i.minus a.length).eval v=i.eval v-xs.length:=by change i.eval v-a.length.eval v=_;rw [left.1]
      have fit: (i.minus a.length).eval v<ys.length:=by rw [idx];simp only [List.length_append] at hit;omega
      simpa only [idx] using right.2 _ fit

theorem computed {d B : ℕ} {raw m : ℤ→Bool} {v : Fin d→ℕ} {N : Term d} (H:Ready raw m (N.eval v) B) (n q : Term d) (room:q.eval v≤bits (N.eval v)+1)
    (short:n.eval v≤bits (N.eval v)+1) (fit:q.eval v<2^(n.eval v)):
    Fits (number N n q) v m (CircuitEncoding.Code.field (n.eval v) (q.eval v)):=by
  refine ⟨(CircuitEncoding.Code.field_length ..).symm,?_⟩
  intro i hi
  have small:i.eval v<n.eval v:=by simpa only [CircuitEncoding.Code.field_length] using hi
  let j:Fin (n.eval v):=⟨i.eval v,small⟩
  have h:=UniversalGenerator.digits_bit (n.eval v) (q.eval v) fit j
  have degree: ((n.minus (.constant 1)).minus i).eval v=n.eval v-1-i.eval v:=rfl
  rw [number,public_value H q _ room (by rw [degree];omega),degree]
  simpa only [CircuitEncoding.Code.field,List.getElem_ofFn,j] using h.symm

theorem bytes {w : ℕ} (c : Circuit w) (N p n : Term d) (v : Fin d→ℕ) (m : ℤ→Bool)
    (H:InputState c (N.eval v) m) (fit:p.eval v+n.eval v≤(entries c).length):
    Fits (data p n) v m ((((entries c).drop (p.eval v)).take (n.eval v)).map Prod.snd):=by
  let xs:=entries c
  have len:((((entries c).drop (p.eval v)).take (n.eval v)).map Prod.snd).length=n.eval v:=by
    simp only [List.length_map,List.length_take,List.length_drop];omega
  refine ⟨len.symm,?_⟩;intro i h
  have index_:i.eval v<n.eval v:=len ▸ h
  let r:=p.eval v+i.eval v
  have in_:r<xs.length:=by dsimp [r,xs];omega
  have memory_:lane m r 2=lane (CompactWords.memory xs) r 2:=H.memory_.lane r 2 (by
    have cap:=H.enough;change xs.length≤N.eval v at cap;unfold flagBase;omega)
  rw [data,CompactWords.read]
  exact memory_.trans ((position xs r in_).2.trans (by simp only [List.getElem_map,List.getElem_take,List.getElem_drop];rfl))

end Paper7.CircuitLanguages.Relativized.WitnessFields
#print axioms Paper7.CircuitLanguages.Relativized.WitnessFields.computed
#print axioms Paper7.CircuitLanguages.Relativized.WitnessFields.bytes


