import Paper7.NativeCRTInitialState
import Paper7.NativeCRTIteration

namespace Paper7.NativeCRTPrimeLoop
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def body (a w ra:Term k):Family (k+1):=NativeCRTGuarded.family a.up w.up
  (.var (Fin.last k)) (ra.up.plus ((Term.var (Fin.last k)).times w.up))
def family (a w ra n:Term k):Family k:=.each n (body a w ra)
def sequence (a w ra:Term k) (v:Fin k→ℕ) (n:ℕ):List Row:=
  (List.range n).flatMap (fun i=>(body a w ra).rows (extend v i))

theorem one (a w ra:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool) (i M X r:ℕ)
    (wp:0<w.eval v) (prime:i.Prime) (odd_:i≠2) (unit_:M%i≠0)
    (rq:r< i) (Mpos:0<M) (Xsmall:X<M) (room:M*i<2^(w.eval v))
    (rf:ra.eval v+i*w.eval v+w.eval v≤a.eval v)
    (mw:view mem (a.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) M)
    (xw:view mem (a.eval v+w.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) X)
    (rw_:view mem (ra.eval v+i*w.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) r):
    let out:=rows 0 mem ((body a w ra).rows (extend v i))
    view out (a.eval v) (2*w.eval v)=NativeCRTMergeFile.file (w.eval v) (M*i) (NativeIntegerCRT.merge M X r i) ∧
      ∀j:ℕ,j<a.eval v→ out j=mem j:=by
  have h:=NativeCRTGuarded.selected a.up w.up (.var (Fin.last k))
    (ra.up.plus ((Term.var (Fin.last k)).times w.up)) (extend v i) mem M X r
  simp only [Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,extend,Fin.lastCases_last] at h
  exact h wp prime odd_ unit_ rq Mpos Xsmall room rf mw xw rw_

theorem skip (a w ra:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool) (i:ℕ) (unused:¬(i.Prime ∧ i≠2)):
    let out:=rows 0 mem ((body a w ra).rows (extend v i))
    view out (a.eval v) (2*w.eval v)=view mem (a.eval v) (2*w.eval v) ∧
      ∀j:ℕ,j<a.eval v→ out j=mem j:=by
  have h:=NativeCRTGuarded.skipped a.up w.up (.var (Fin.last k))
    (ra.up.plus ((Term.var (Fin.last k)).times w.up)) (extend v i) mem
  simp only [Term.eval,Term.lifted,extend,Fin.lastCases_last] at h
  exact h unused

theorem steps (a w ra:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool) (r:ℕ→ℕ) (count:ℕ)
    (wp:0<w.eval v) (rf:ra.eval v+count*w.eval v≤a.eval v)
    (answers:∀i<count,i.Prime→ i≠2→ r i< i)
    (words:∀i<count,i.Prime→ i≠2→ view mem (ra.eval v+i*w.eval v) (w.eval v)=
      NativeCRTMergeFile.padded (w.eval v) (r i))
    (budget:∀i≤count,(NativeCRTIteration.state r i).1<2^(w.eval v))
    (initial:view mem (a.eval v) (2*w.eval v)=NativeCRTMergeFile.file (w.eval v) 1 0)
    (n:ℕ) (within:n≤count):
    let out:=rows 0 mem (sequence a w ra v n)
    view out (a.eval v) (2*w.eval v)=NativeCRTMergeFile.file (w.eval v)
      (NativeCRTIteration.state r n).1 (NativeCRTIteration.state r n).2 ∧
      ∀j:ℕ,j<a.eval v→ out j=mem j:=by
  induction n with
  | zero=>exact ⟨initial,fun _ _=>rfl⟩
  | succ i ih=>
    let now:=rows 0 mem (sequence a w ra v i)
    have old:=ih (by omega)
    have fit:ra.eval v+i*w.eval v+w.eval v≤a.eval v:=by
      have h:=Nat.mul_le_mul_right (w.eval v) (show i+1≤count by omega)
      rw [Nat.add_mul,Nat.one_mul] at h
      omega
    have parsed:=NativeCRTInitialState.parts now (a.eval v) (w.eval v)
      (NativeCRTIteration.state r i).1 (NativeCRTIteration.state r i).2 old.1
    have more:sequence a w ra v (i+1)=sequence a w ra v i++(body a w ra).rows (extend v i):=by
      simp only [sequence,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    have inv:=NativeCRTIteration.complete r i (fun q h hp hn=>answers q (by omega) hp hn)
    dsimp only
    rw [more,rows_append]
    by_cases used:i.Prime ∧ i≠2
    · have nextM:(NativeCRTIteration.state r (i+1)).1=(NativeCRTIteration.state r i).1*i:=by
        rw [NativeCRTIteration.state,if_pos used]
      have room:(NativeCRTIteration.state r i).1*i<2^(w.eval v):=by
        rw [←nextM];exact budget (i+1) within
      have operand:view now (ra.eval v+i*w.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) (r i):=
        (below_view mem now (a.eval v) _ _ old.2 fit).trans (words i (by omega) used.1 used.2)
      have stage:=one a w ra v now i (NativeCRTIteration.state r i).1 (NativeCRTIteration.state r i).2 (r i)
        wp used.1 used.2 (NativeCRTIteration.next_unit r i used.1) (answers i (by omega) used.1 used.2)
        (by omega) inv.1 room fit parsed.1 parsed.2 operand
      rw [NativeCRTIteration.state,if_pos used]
      exact ⟨stage.1,fun j hj=>(stage.2 j hj).trans (old.2 j hj)⟩
    · have stage:=skip a w ra v now i used
      rw [NativeCRTIteration.state,if_neg used]
      exact ⟨stage.1.trans old.1,fun j hj=>(stage.2 j hj).trans (old.2 j hj)⟩

end Paper7.NativeCRTPrimeLoop
#print axioms Paper7.NativeCRTPrimeLoop.steps
