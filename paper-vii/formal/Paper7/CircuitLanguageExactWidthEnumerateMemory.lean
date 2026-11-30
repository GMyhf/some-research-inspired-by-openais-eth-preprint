import Paper7.CircuitLanguageExactWidthEnumerateInputs
import Paper7.CircuitOracleWitnessFields
import Paper7.CircuitOracleCompactPairFile

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
open Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactWords CompactMemory WitnessFields
open Counter.MarkScan

def afterSize (e : Term k):=(e.times (.constant 2)).plus (.constant 1)
def originalSize (N e : Term k):=N.minus (afterSize e)
def rawField (a n : Term k):Field k:=⟨n,fun i=>.bit (a.plus i)⟩
def question (N e w j : Term k):Field k:=
  let n:=originalSize N e
  append (append (append (fill n true) (lit [false])) (rawField (afterSize e) n)) (number N w j)

theorem first_bounded (xs : Word):∃b≤xs.length,FirstZero (NativeBinary.memory xs) b:=by
  let p:=fun j : ℕ=>lane (NativeBinary.memory xs) j 2=false
  have end_:p xs.length:=by
    change Streaming.sym false xs (xs.length*3+2:ℕ)=false
    rw [WitnessShape.digit,List.getElem?_eq_none (by omega)];rfl
  have exists_:∃j,p j:=⟨_,end_⟩
  refine ⟨Nat.find exists_,Nat.find_min' exists_ end_,?_,Nat.find_spec exists_⟩
  intro i hi
  cases h:lane (NativeBinary.memory xs) i 2 with
  | false=>exact False.elim ((Nat.find_min exists_ hi) h)
  | true=>rfl

theorem source_ready (xs : Word) (N : Term k) (v : Fin k→ℕ) (sz:N.eval v=xs.length):
    ∃b,Ready (NativeBinary.memory xs) (Interpreter.rows 0 (NativeBinary.memory xs) ((CompactMemory.program N).rows v)) (N.eval v) b:=by
  obtain ⟨b,h,zone⟩:=first_bounded xs
  exact ⟨b,prepared N v _ b zone (sz ▸ h)⟩

theorem lift_header {raw m : ℤ→Bool} {n b : ℕ} (H:Ready raw m n b) {s a : ℕ}
    (inside:s+a<flagBase n) (head:ResidueHeaders.Header raw s a):ResidueHeaders.Header m s a:=by
  rw [ResidueHeaders.spec] at head ⊢
  exact ⟨fun i hi=>(H.prefix_ (s+i) (by omega)).trans (head.1 i hi),(H.prefix_ _ inside).trans head.2⟩

theorem question_value (N e w j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (z : Word) (u : ℕ) {b : ℕ}
    (len:N.eval v=(source u z).length) (width_:w.eval v=u) (count:e.eval v=2^u)
    (small:j.eval v<2^u) (H:Ready (NativeBinary.memory (source u z)) m (N.eval v) b):
    Fits (question N e w j) v m (query z u (j.eval v)):=by
  have E:2^u≤N.eval v:=by rw [len,source_parts,List.length_append,prefix_size];omega
  have un:u≤N.eval v:=(Nat.lt_two_pow_self (n:=u)).le.trans E
  have offset:(afterSize e).eval v=(envelope u).length:=by
    simp only [afterSize,Term.plus,Term.eval,Bin.eval,Term.times_value,count,prefix_size,Nat.mul_comm (2^u) 2]
  have size_:(originalSize N e).eval v=z.length:=by
    change N.eval v-(afterSize e).eval v=z.length
    rw [offset,len,source_parts,List.length_append];omega
  have valid:Fits (rawField (afterSize e) (originalSize N e)) v m z:=by
    refine ⟨size_,?_⟩;intro i hi
    simp only [rawField,UniformTableau.bit_value,Term.plus,Term.eval,Bin.eval,offset]
    rw [H.prefix_ _ (by rw [len,source_parts,List.length_append];unfold flagBase;omega)]
    change Streaming.sym false (source u z) ((envelope u).length+i.eval v:ℕ)=_
    rw [source_parts,WitnessShape.digit,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem hi];rfl
  have nums:=computed H w j (by unfold bits;omega) (by rw [width_];unfold bits;omega) (by rwa [width_])
  have first:=filled (originalSize N e) true v m
  rw [size_] at first;rw [width_] at nums
  have answer:=appended (appended (appended first (literal [false] v m)) valid) nums
  simpa only [question,query,Counter.Tagged.pairWord,Fields.unary,List.append_assoc] using answer

end Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust.question_value

