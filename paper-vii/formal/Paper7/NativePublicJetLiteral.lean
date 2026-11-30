import Paper7.NativePublicBinaryField
import Paper7.NativeJetIntegerBlock

/-! A public natural-number parameter is physically converted, using
Pascal digit generation and the binary accumulator, to every coordinate
of its image in the original growing truncated quotient ring. -/
namespace Paper7.NativePublicJet
open NativeBinary NativeJetBinaryPower NativeJetInteger WordSimulation.MultiTape
  CounterCode.Stmt.Emitter Interpreter Flat CircuitLanguages.Preparation
  FinitePrecision PermissionJetRingRegisters Polynomial
open scoped Polynomial

theorem number_view (m : ℤ→Bool) (a count : ℕ):
    number (fun i=>m (a+i:ℕ)) count=exponent (view m a count):=by
  rw [exponent,view_length]
  apply number_congr
  intro i hi
  have hit:=memory_at (view m a count) ⟨i,by rw [view_length];exact hi⟩
  simpa only [view_ofFn,List.get_eq_getElem,List.getElem_ofFn] using hit.symm

def countT (s : Term k):=s.plus (.constant 1)
def fieldT (s n b : Term k):=ResidueDigits.limit s n b
def capT (s n b : Term k):=(fieldT s n b).plus (countT s)
def code (w ell e s n b : Term k):Family k:=
  .seq (NativePublicBinary.code s n b)
    (unsignedT w ell e (fieldT s n b) (countT s) (capT s n b))
def resultT (w ell e s n b : Term k):=
  unsignedEndT w ell e (countT s) (capT s n b)

theorem value (w ell e s n b : Term k) (v : Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {d:ℕ}
    (degree:f.natDegree=d+1) (ed:e.eval v=d+1)
    (m : ℤ→Bool) (bound:n.eval v<2^(s.eval v+1)):
    let out:=rows 0 m ((code w ell e s n b).rows v)
    (∀j:ℕ,j≤b.eval v → out j=m j) ∧
      rep f hm degree out ((resultT w ell e s n b).eval v)
        (n.eval v:AlgebraWord f (w.eval v) (ell.eval v)):=by
  let p:=rows 0 m ((NativePublicBinary.code s n b).rows v)
  have first:=NativePublicBinary.generated s n b v m
  have space:=ResidueDigits.space s n b v
  have counted:number (fun i=>p ((fieldT s n b).eval v+i:ℕ)) ((countT s).eval v)=n.eval v:=by
    rw [number_view]
    change exponent (view p ((ResidueDigits.limit s n b).eval v) (s.eval v+1))=n.eval v
    rw [first.1,padded_exact _ _ bound]
  have second:=unsigned_value f hm degree (w.eval v) (ell.eval v)
    ((fieldT s n b).eval v) ((countT s).eval v) ((capT s n b).eval v) p
    (by simp only [capT,Term.plus,Term.eval,Bin.eval];omega)
  dsimp only at second
  rw [counted] at second
  dsimp only
  simp only [code,Family.rows,rows_append,unsigned_rows,resultT,unsigned_end,ed]
  refine ⟨?_,second.2⟩
  intro j hj
  apply (second.1 j ?_).trans (first.2 j hj)
  simp only [capT,fieldT,Term.plus,Term.eval,Bin.eval]
  omega

#print axioms value
end Paper7.NativePublicJet
