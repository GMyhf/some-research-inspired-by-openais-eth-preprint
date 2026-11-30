import Paper7.NativePrimeHornerWord
import Paper7.NativePrimeHornerValue

namespace Paper7.NativePrimeHorner
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def body (q gen acc coeff n len:Term k):Family (k+1):=
  word q.up gen.up acc.up
    (coeff.up.plus (((len.up.minus (.constant 1)).minus (.var (Fin.last k))).times n.up)) n.up

def loop (q gen acc coeff n len:Term k):Family k:=.each len (body q gen acc coeff n len)
def sequence (q gen acc coeff n len:Term k) (v:Fin k→ℕ) (i:ℕ):List Row:=
  (List.range i).flatMap (fun j=>(body q gen acc coeff n len).rows (extend v j))

theorem one (q gen acc coeff n len:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (g x c i:ℕ)
    (pos:0<q.eval v) (gq:g<q.eval v) (xq:x<q.eval v) (small:c<2^(n.eval v))
    (gf:gen.eval v+q.eval v≤acc.eval v)
    (cf:coeff.eval v+(len.eval v-1-i)*n.eval v+n.eval v≤acc.eval v)
    (gb:∀j<q.eval v,m (gen.eval v+j:ℕ)=decide (j=g))
    (ab:∀j<q.eval v,m (acc.eval v+j:ℕ)=decide (j=x))
    (cb:view m (coeff.eval v+(len.eval v-1-i)*n.eval v) (n.eval v)=
      (BitStream.low (n.eval v) c []).reverse):
    let out:=rows 0 m ((body q gen acc coeff n len).rows (extend v i))
    (∀j<q.eval v,out (acc.eval v+j:ℕ)=decide (j=(x*g+c)%q.eval v)) ∧
      ∀j:ℕ,j<acc.eval v→ out j=m j:=by
  have h:=word_computed q.up gen.up acc.up
    (coeff.up.plus (((len.up.minus (.constant 1)).minus (.var (Fin.last k))).times n.up)) n.up
    (extend v i) m g x c
  simp only [Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value,Term.lifted,
    extend,Fin.lastCases_last] at h
  exact h pos gq xq small gf cf gb ab cb

theorem steps (q gen acc coeff n len:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (g:ℕ) (c:ℕ→ℕ)
    (pos:0<q.eval v) (gq:g<q.eval v)
    (gf:gen.eval v+q.eval v≤acc.eval v)
    (cf:coeff.eval v+len.eval v*n.eval v≤acc.eval v)
    (small:∀j<len.eval v,c j<2^(n.eval v))
    (gb:∀j<q.eval v,m (gen.eval v+j:ℕ)=decide (j=g))
    (cb:∀j<len.eval v,view m (coeff.eval v+j*n.eval v) (n.eval v)=
      (BitStream.low (n.eval v) (c j) []).reverse)
    (initial:∀j<q.eval v,m (acc.eval v+j:ℕ)=decide (j=0))
    (i:ℕ) (within:i≤len.eval v):
    let out:=rows 0 m (sequence q gen acc coeff n len v i)
    (∀j<q.eval v,out (acc.eval v+j:ℕ)=decide (j=state (q.eval v) g c (len.eval v) i)) ∧
      ∀j:ℕ,j<acc.eval v→ out j=m j:=by
  induction i with
  | zero=>exact ⟨initial,fun _ _=>rfl⟩
  | succ i ih=>
    let now:=rows 0 m (sequence q gen acc coeff n len v i)
    have old:=ih (by omega)
    have idx:len.eval v-1-i<len.eval v:=by omega
    have fit:coeff.eval v+(len.eval v-1-i)*n.eval v+n.eval v≤acc.eval v:=by
      have b:=Nat.mul_le_mul_right (n.eval v) idx
      rw [Nat.succ_mul] at b
      omega
    have generator:∀j<q.eval v,now (gen.eval v+j:ℕ)=decide (j=g):=by
      intro j hj;exact (old.2 _ (by omega)).trans (gb j hj)
    have word_:view now (coeff.eval v+(len.eval v-1-i)*n.eval v) (n.eval v)=
        (BitStream.low (n.eval v) (c (len.eval v-1-i)) []).reverse:=
      (below_view m now (acc.eval v) _ _ old.2 fit).trans (cb _ idx)
    have h:=one q gen acc coeff n len v now g (state (q.eval v) g c (len.eval v) i)
      (c (len.eval v-1-i)) i pos gq (state_small _ _ _ _ pos _) (small _ idx)
      gf fit generator old.1 word_
    have more:sequence q gen acc coeff n len v (i+1)=sequence q gen acc coeff n len v i++
        (body q gen acc coeff n len).rows (extend v i):=by
      simp only [sequence,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    dsimp only
    rw [more,rows_append]
    exact ⟨h.1,fun j hj=>(h.2 j hj).trans (old.2 j hj)⟩

end Paper7.NativePrimeHorner
#print axioms Paper7.NativePrimeHorner.steps
