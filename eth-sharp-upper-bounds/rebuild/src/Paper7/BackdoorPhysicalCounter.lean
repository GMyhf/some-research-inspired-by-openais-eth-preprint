import Paper7.BackdoorPhysicalCounterBits

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Counter
open Logic Scan CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def size_ (a:Array k):Term k:=((.constant 1:Term k).plus a.length).plus a.length
def field (ds:List (Fin 3)) (j:ℕ):Bool:=
  if j=0 then (Trits.advance ds).1 else if j<1+ds.length then flagAt (Trits.advance ds).2 1 (j-1)
  else flagAt (Trits.advance ds).2 2 (j-(1+ds.length))
def fresh (a:Array k) (j:Term k):Formula k:=
  let offset:=(.constant 1:Term k).plus a.length
  whenEq j (.constant 0) (carry a a.length) (whenLT j offset (digitBit a false (j.minus (.constant 1))) (digitBit a true (j.minus offset)))
theorem fresh_field {a:Array k} {ds:List (Fin 3)} (s:Source a v m D ds) (j:Term k) (hj:j.eval v<1+ds.length+ds.length):
    (fresh a j).Yields v m D (field ds (j.eval v)):=by
  apply branch_yields
  · intro z;change j.eval v=0 at z;rw [field,if_pos z,Trits.final_carry,←s.len];exact carried s _ (by rw [s.len])
  · intro z;change j.eval v≠0 at z;rw [field,if_neg z]
    let y:=(.constant 1:Term k).plus a.length;have yf:y.eval v=1+ds.length:=congrArg (1+·) s.len
    apply branch_yields
    · intro b;change j.eval v+1-y.eval v=0 at b;rw [yf] at b
      have q:j.eval v<1+ds.length:=by omega
      rw [if_pos q];apply changed s false (j.minus (.constant 1));change j.eval v-1<ds.length;omega
    · intro b;change j.eval v+1-y.eval v≠0 at b;rw [yf] at b
      have q:¬j.eval v<1+ds.length:=by omega
      rw [if_neg q,←yf];apply changed s true (j.minus y);change j.eval v-y.eval v<ds.length;omega

def build (a:Array k) (T:Term k):Family k:=lineWrite (size_ a) T (fresh a.up (last k))
def increment (a:Array k) (overflow T:Term k):Family k:=
  .seq (build a T) (CircuitBlocks.Feedback.Search.copy (size_ a) T overflow)

theorem incremented (a:Array k) (overflow T:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (ds:List (Fin 3))
    (src:Source a v m (T.eval v) ds) (ones:a.ones.eval v=overflow.eval v+1) (twos:a.twos.eval v=overflow.eval v+1+ds.length)
    (place:overflow.eval v+1+ds.length+ds.length≤T.eval v):
    let out:=rows 0 m ((increment a overflow T).rows v)
    out (overflow.eval v)=(Trits.advance ds).1 ∧ Source a v out (T.eval v) (Trits.advance ds).2 ∧
      (∀j:ℕ,j<T.eval v → j<overflow.eval v ∨ overflow.eval v+1+ds.length+ds.length≤j → out j=m j):=by
  let b:=ds.length;let p:=overflow.eval v;let mid:=rows 0 m ((build a T).rows v)
  let out:=rows 0 mid ((CircuitBlocks.Feedback.Search.copy (size_ a) T overflow).rows v)
  have sz:(size_ a).eval v=1+b+b:=by change 1+a.length.eval v+a.length.eval v=_;rw [src.len]
  obtain ⟨word,pre⟩:=line_result (size_ a) T (fresh a.up (last k)) v m (field ds) (by
    intro j hj;simpa only [last_value] using fresh_field (src.up j) (last k) (by rw [last_value];exact hj.trans_eq sz))
  obtain ⟨copy_,same⟩:=CircuitBlocks.Feedback.Search.copied (size_ a) T overflow v mid (by rw [sz];change p+1+b+b≤_ at place;omega)
  have at_ (i:ℕ) (hi:i<1+b+b):out (p+i:ℕ)=field ds i:=(copy_ i (hi.trans_eq sz.symm)).trans (word i (hi.trans_eq sz.symm))
  have len:=(Trits.advance_length ds)
  simp only [increment,Family.rows,rows_append]
  refine ⟨?_,⟨src.len.trans len.symm,len ▸ src.oneRoom,len ▸ src.twoRoom,?_,?_⟩,?_⟩
  · simpa only [Nat.add_zero,field,if_true] using at_ 0 (by omega)
  · intro i hi;have ib:i<b:=hi.trans_eq len
    have where_:a.ones.eval v+i=p+(i+1):=by rw [ones];change p+1+i=p+(i+1);omega
    rw [where_];have val:=at_ (i+1) (by omega);rw [field,if_neg (by omega),if_pos (by change i+1<1+b;omega)] at val
    exact val
  · intro i hi;have ib:i<b:=hi.trans_eq len
    have where_:a.twos.eval v+i=p+(1+b+i):=by rw [twos];change p+1+b+i=p+(1+b+i);omega
    rw [where_];have val:=at_ (1+b+i) (by omega);rw [field,if_neg (by omega),if_neg (by change ¬1+b+i<1+b;omega)] at val
    simpa only [b,Nat.add_sub_cancel_left] using val
  · intro j hj apart;exact (same j (by rw [sz];change j<p ∨ p+1+b+b≤j at apart;omega)).trans (pre j hj)

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Counter
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Counter.incremented
