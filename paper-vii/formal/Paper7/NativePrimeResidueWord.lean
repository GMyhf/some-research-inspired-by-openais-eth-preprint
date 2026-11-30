import Paper7.NativePrimeResidueTable
import Paper7.NativeBinaryPaddedCodec

namespace Paper7.NativePrimeBinaryResidue
open NativeBinary NativeJetBinaryPower WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree

theorem number_view (m:ℤ→Bool) (a n:ℕ):
    number (fun i=>m (a+i:ℕ)) n=exponent (view m a n):=by
  unfold exponent
  rw [view_length]
  apply number_congr
  intro i hi
  have h:=memory_at (view m a n) ⟨i,by rw [view_length];exact hi⟩
  simpa only [view_ofFn,List.get_eq_getElem,List.getElem_ofFn] using h.symm

def result (b q n:Term k):Term k:=b.plus (n.times q)

theorem word (b q a n:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x:ℕ)
    (pos:0<q.eval v) (fit:a.eval v+n.eval v≤b.eval v) (bound:x<2^(n.eval v))
    (raw:view m (a.eval v) (n.eval v)=(BitStream.low (n.eval v) x []).reverse):
    let out:=rows 0 m ((family b q a n).rows v)
    (∀j<q.eval v,out ((result b q n).eval v+j:ℕ)=decide (j=x%q.eval v)) ∧
      ∀j:ℕ,j<b.eval v→ out j=m j:=by
  have h:=computed b q a n v m pos fit
  have val_:value (q.eval v) (fun i=>m (a.eval v+i:ℕ)) (n.eval v)=x%q.eval v:=by
    rw [value,number_view,raw,padded_exact _ _ bound]
  refine ⟨?_,h.2⟩
  intro j hj
  have bit:=h.1 (n.eval v) le_rfl j hj
  rw [val_] at bit
  simpa only [result,Term.plus,Term.eval,Bin.eval,Term.times_value,site,Cuboid.index,
    Nat.one_mul,Nat.zero_mul,Nat.add_zero] using bit

end Paper7.NativePrimeBinaryResidue
#print axioms Paper7.NativePrimeBinaryResidue.word
