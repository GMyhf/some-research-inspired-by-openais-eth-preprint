import Paper7.NativeD2ReplyRound

namespace Paper7.NativeD2Reply
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  NativePrimeLogarithm

def lengthAt (vertices q:Term k):Term k:=
  (Term.constant 1).plus (vertices.times (q.minus (.constant 2)))
def coeffAt (coeff n width q:Term k):Term k:=coeff.plus (q.times (width.times n))
def residueAt (res w q:Term k):Term k:=res.plus (q.times w)
def body (coeff n width vertices w res flag:Term k):Family (k+1):=
  let q:Term (k+1):=.var (Fin.last k)
  guarded q (coeffAt coeff.up n.up width.up q) n.up (lengthAt vertices.up q) w.up
    (residueAt res.up w.up q) flag.up

def family (coeff n width vertices w res flag count:Term k):Family k:=
  .each count (body coeff n width vertices w res flag)
def sequence (coeff n width vertices w res flag:Term k) (v:Fin k→ℕ) (i:ℕ):List Row:=
  (List.range i).flatMap (fun j=>(body coeff n width vertices w res flag).rows (extend v j))
def length (v q:ℕ):ℕ:=1+v*(q-2)
def residue (v q:ℕ) (c:ℕ→ℕ):ℕ:=NativePrimeHorner.polynomial (generator q) c (length v q)%q

theorem one (coeff n width vertices w res flag:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (q:ℕ) (c:ℕ→ℕ) (prime:q.Prime) (odd_:q≠2) (wp:0<w.eval v)
    (fit:coeff.eval v+q*(width.eval v*n.eval v)+(length (vertices.eval v) q)*n.eval v≤res.eval v+q*w.eval v)
    (space:res.eval v+q*w.eval v+w.eval v≤flag.eval v)
    (small:∀j<length (vertices.eval v) q,c j<2^(n.eval v))
    (cb:∀j<length (vertices.eval v) q,view m (coeff.eval v+q*(width.eval v*n.eval v)+j*n.eval v) (n.eval v)=
      (BitStream.low (n.eval v) (c j) []).reverse):
    let out:=rows 0 m ((body coeff n width vertices w res flag).rows (extend v q))
    view out (res.eval v+q*w.eval v) (w.eval v)=
      (BitStream.low (w.eval v) (residue (vertices.eval v) q c) []).reverse ∧
      ∀j:ℕ,j<res.eval v+q*w.eval v→ out j=m j:=by
  have h:=selected (.var (Fin.last k))
    (coeffAt coeff.up n.up width.up (.var (Fin.last k))) n.up
    (lengthAt vertices.up (.var (Fin.last k))) w.up (residueAt res.up w.up (.var (Fin.last k))) flag.up
    (extend v q) m c
  simp only [coeffAt,lengthAt,residueAt,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value,Term.lifted,
    extend,Fin.lastCases_last] at h
  exact h prime odd_ wp fit space small cb

theorem skip (coeff n width vertices w res flag:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (q:ℕ) (unused:¬(q.Prime ∧ q≠2)):
    let out:=rows 0 m ((body coeff n width vertices w res flag).rows (extend v q))
    ∀j:ℕ,j<flag.eval v→ out j=m j:=by
  have h:=skipped (.var (Fin.last k))
    (coeffAt coeff.up n.up width.up (.var (Fin.last k))) n.up
    (lengthAt vertices.up (.var (Fin.last k))) w.up (residueAt res.up w.up (.var (Fin.last k))) flag.up
    (extend v q) m
  simp only [Term.eval,Term.lifted,extend,Fin.lastCases_last] at h
  exact h unused

theorem steps (coeff n width vertices w res flag:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (count:ℕ) (c:ℕ→ℕ→ℕ) (wp:0<w.eval v)
    (fit:coeff.eval v+count*(width.eval v*n.eval v)≤res.eval v)
    (space:res.eval v+count*w.eval v≤flag.eval v)
    (widths:∀q<count,length (vertices.eval v) q≤width.eval v)
    (small:∀q<count,q.Prime→ q≠2→ ∀j<length (vertices.eval v) q,c q j<2^(n.eval v))
    (words:∀q<count,q.Prime→ q≠2→ ∀j<length (vertices.eval v) q,
      view m (coeff.eval v+q*(width.eval v*n.eval v)+j*n.eval v) (n.eval v)=
        (BitStream.low (n.eval v) (c q j) []).reverse)
    (i:ℕ) (within:i≤count):
    let out:=rows 0 m (sequence coeff n width vertices w res flag v i)
    (∀q< i,q.Prime→ q≠2→ view out (res.eval v+q*w.eval v) (w.eval v)=
      (BitStream.low (w.eval v) (residue (vertices.eval v) q (c q)) []).reverse) ∧
      ∀j:ℕ,j<res.eval v→ out j=m j:=by
  induction i with
  | zero=>exact ⟨fun q h=>by omega,fun _ _=>rfl⟩
  | succ i ih=>
    let now:=rows 0 m (sequence coeff n width vertices w res flag v i)
    have old:=ih (by omega)
    have ib:i<count:=by omega
    have block:coeff.eval v+i*(width.eval v*n.eval v)+length (vertices.eval v) i*n.eval v≤res.eval v:=by
      have h:=Nat.mul_le_mul_right (width.eval v*n.eval v) ib
      rw [Nat.succ_mul] at h
      have l:=Nat.mul_le_mul_right (n.eval v) (widths i ib)
      omega
    have rb:res.eval v+i*w.eval v+w.eval v≤flag.eval v:=by
      have h:=Nat.mul_le_mul_right (w.eval v) ib
      rw [Nat.succ_mul] at h
      omega
    have more:sequence coeff n width vertices w res flag v (i+1)=
        sequence coeff n width vertices w res flag v i++(body coeff n width vertices w res flag).rows (extend v i):=by
      simp only [sequence,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    dsimp only
    rw [more,rows_append]
    by_cases used:i.Prime ∧ i≠2
    · have ws:∀j<length (vertices.eval v) i,
          view now (coeff.eval v+i*(width.eval v*n.eval v)+j*n.eval v) (n.eval v)=
            (BitStream.low (n.eval v) (c i j) []).reverse:=by
        intro j hj
        have h:=Nat.mul_le_mul_right (n.eval v) hj
        rw [Nat.succ_mul] at h
        exact (below_view m now (res.eval v) _ _ old.2 (by omega)).trans (words i ib used.1 used.2 j hj)
      have round:=one coeff n width vertices w res flag v now i (c i) used.1 used.2 wp
        (by omega) rb (small i ib used.1 used.2) ws
      refine ⟨?_,fun j hj=>(round.2 j (by omega)).trans (old.2 j hj)⟩
      intro q hq qp qo
      by_cases qi:q=i
      · subst q;exact round.1
      · have qi':q< i:=by omega
        have h:=Nat.mul_le_mul_right (w.eval v) qi'
        rw [Nat.succ_mul] at h
        exact (below_view now _ (res.eval v+i*w.eval v) _ _ round.2 (by omega)).trans (old.1 q qi' qp qo)
    · have keep:=skip coeff n width vertices w res flag v now i used
      refine ⟨?_,fun j hj=>(keep j (by omega)).trans (old.2 j hj)⟩
      intro q hq qp qo
      have qi:q< i:=by
        by_contra no
        have eq:q=i:=by omega
        subst q
        exact used ⟨qp,qo⟩
      have h:=Nat.mul_le_mul_right (w.eval v) (show q<count by omega)
      rw [Nat.succ_mul] at h
      exact (below_view now _ (flag.eval v) _ _ keep (by omega)).trans (old.1 q qi qp qo)

end Paper7.NativeD2Reply
#print axioms Paper7.NativeD2Reply.steps
