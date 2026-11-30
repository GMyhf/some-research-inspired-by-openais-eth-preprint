import Paper7.NativeMonicHornerStep

namespace Paper7.NativeMonicHorner
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision

def body (w n coeff acc data len d:Term k):Family (k+1):=
  step w.up n.up coeff.up acc.up
    (data.up.plus (w.up.times ((len.up.minus (.constant 1)).minus (.var (Fin.last k))))) d.up
def loop (w n coeff acc data len d:Term k):Family k:=.each len (body w n coeff acc data len d)
def sequence (w n coeff acc data len d:Term k) (v:Fin k→ℕ) (i:ℕ):List Row:=
  (List.range i).flatMap (fun j=>(body w n coeff acc data len d).rows (extend v j))

theorem body_computed (w n coeff acc data len d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (c a:Fin (n.eval v+1)→ℤ) (z:ℤ) (i:ℕ)
    (cf:coeff.eval v+w.eval v*(n.eval v+1)≤acc.eval v)
    (af:acc.eval v+w.eval v*(n.eval v+1)≤d.eval v)
    (zf:data.eval v+w.eval v*(len.eval v-1-i)+w.eval v≤acc.eval v)
    (cb:∀j:Fin (n.eval v+1),view m (coeff.eval v+w.eval v*j.val) (w.eval v)=encode (w.eval v) (c j:Word (w.eval v)))
    (ab:∀j:Fin (n.eval v+1),view m (acc.eval v+w.eval v*j.val) (w.eval v)=encode (w.eval v) (a j:Word (w.eval v)))
    (zb:view m (data.eval v+w.eval v*(len.eval v-1-i)) (w.eval v)=encode (w.eval v) (z:Word (w.eval v))):
    let out:=rows 0 m ((body w n coeff acc data len d).rows (extend v i))
    (∀j:ℕ,j<acc.eval v → out j=m j) ∧
      ∀j:Fin (n.eval v+1),view out (acc.eval v+w.eval v*j.val) (w.eval v)=encode (w.eval v) (insert c a z j:Word (w.eval v)):=by
  have h:=step_computed (w.eval v) (n.eval v) (coeff.eval v) (acc.eval v)
    (data.eval v+w.eval v*(len.eval v-1-i)) (d.eval v) m c a z cf af zf cb ab zb
  simpa only [body,step_printed,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value,Term.lifted,
    extend,Fin.lastCases_last] using h

theorem loop_steps (w n coeff acc data len d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (c:Fin (n.eval v+1)→ℤ) (z:ℕ→ℤ)
    (cf:coeff.eval v+w.eval v*(n.eval v+1)≤acc.eval v)
    (af:acc.eval v+w.eval v*(n.eval v+1)≤d.eval v)
    (zf:data.eval v+w.eval v*len.eval v≤acc.eval v)
    (cb:∀j:Fin (n.eval v+1),view m (coeff.eval v+w.eval v*j.val) (w.eval v)=encode (w.eval v) (c j:Word (w.eval v)))
    (zb:∀j<len.eval v,view m (data.eval v+w.eval v*j) (w.eval v)=encode (w.eval v) (z j:Word (w.eval v)))
    (initial:∀j:Fin (n.eval v+1),view m (acc.eval v+w.eval v*j.val) (w.eval v)=encode (w.eval v) 0)
    (i:ℕ) (within:i≤len.eval v):
    let out:=rows 0 m (sequence w n coeff acc data len d v i)
    (∀j:ℕ,j<acc.eval v → out j=m j) ∧
      ∀j:Fin (n.eval v+1),view out (acc.eval v+w.eval v*j.val) (w.eval v)=
        encode (w.eval v) (state c z (len.eval v) i j:Word (w.eval v)):=by
  induction i with
  | zero=>
    constructor
    · intro j hj;rfl
    · intro j;simpa only [sequence,List.range_zero,List.flatMap_nil,rows,state,Int.cast_zero] using initial j
  | succ i ih=>
    have old:=ih (by omega)
    let now:=rows 0 m (sequence w n coeff acc data len d v i)
    have cnow:∀j:Fin (n.eval v+1),view now (coeff.eval v+w.eval v*j.val) (w.eval v)=encode (w.eval v) (c j:Word (w.eval v)):=by
      intro j
      apply (below_view m now (acc.eval v) _ _ old.1 ?_).trans (cb j)
      have h:=Nat.mul_le_mul_left (w.eval v) j.isLt
      rw [Nat.mul_succ] at h
      omega
    have idx:len.eval v-1-i<len.eval v:=by omega
    have fit:data.eval v+w.eval v*(len.eval v-1-i)+w.eval v≤acc.eval v:=by
      have h:=Nat.mul_le_mul_left (w.eval v) idx
      rw [Nat.mul_succ] at h
      omega
    have znow:view now (data.eval v+w.eval v*(len.eval v-1-i)) (w.eval v)=
        encode (w.eval v) (z (len.eval v-1-i):Word (w.eval v)):=
      (below_view m now (acc.eval v) _ _ old.1 fit).trans (zb _ idx)
    have run_:=body_computed w n coeff acc data len d v now c (state c z (len.eval v) i)
      (z (len.eval v-1-i)) i cf af fit cnow old.2 znow
    simp only [sequence,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    exact ⟨fun j hj=>(run_.1 j hj).trans (old.1 j hj),run_.2⟩

end Paper7.NativeMonicHorner
#print axioms Paper7.NativeMonicHorner.loop_steps
