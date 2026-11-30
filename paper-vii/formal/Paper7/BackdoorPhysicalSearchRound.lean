import Paper7.BackdoorPhysicalTrial
import Paper7.BackdoorPhysicalCounter

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Search
open Logic Scan CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def counter (l:Layout k):Counter.Array k:=⟨l.height,l.ones,l.twos⟩
structure Bank (l:Layout k) (p:Term k) (v:Fin k→ℕ) (L:Input n r) (ds:List (Fin 3)):Prop extends Fits l v L ds where
  positive:0<p.eval v
  termsStart:0<l.table_.eval v
  allowStart:0<l.allow.eval v
  termsEnd:l.table_.eval v+(occurrences L).length*n≤p.eval v
  allowEnd:l.allow.eval v+n≤p.eval v
  onePos:l.ones.eval v=p.eval v+1
  twoPos:l.twos.eval v=p.eval v+1+ds.length
  bookEnd:p.eval v+1+ds.length+ds.length≤l.live.eval v

def runRound (l:Layout k) (p:Term k):Family k:=
  .seq (trial l) (.seq (Counter.increment (counter l) p l.scratch)
    (gateTemplate l.live p (.constant 0) (· || ·)))

theorem processed (l:Layout k) (p:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (L:Input n r) (A:Support n) (ds:List (Fin 3))
    (fit:Bank l p v L ds) (raw:DataBits l v m L A ds):
    let out:=rows 0 m ((runRound l p).rows v);let ans:=result L A ds;let mv:=Trits.advance ds
    out 0=(ans.1 || mv.1) ∧ Register l v out ans ∧ DataBits l v out L A mv.2 ∧
      (∀i:ℕ,0 < i → i < p.eval v → out i=m i):=by
  let v1:=rows 0 m ((trial l).rows v);let v2:=rows 0 v1 ((Counter.increment (counter l) p l.scratch).rows v)
  let out:=rows 0 v2 ((gateTemplate l.live p (.constant 0) (· || ·)).rows v)
  let b:=ds.length;let H:=l.live.eval v;let z:=p.eval v;let T:=l.scratch.eval v
  have part:=tried l v m L A ds fit.toFits raw;have old:=raw.keep fit.toFits part.2
  have end_:z+1+b+b≤H:=fit.bookEnd;have free:H+1+n≤T:=fit.free;have pos:0<z:=fit.positive
  have src:Counter.Source (counter l) v v1 T ds:=⟨fit.height,fit.ones.trans (by omega),fit.twos.trans (by omega),old.ones,old.twos⟩
  obtain ⟨carry,next_,same⟩:=Counter.incremented (counter l) p l.scratch v v1 ds src fit.onePos fit.twoPos (by omega)
  have one (j:ℕ):out j=(if j=0 then v2 H || v2 z else v2 j):=CircuitBlocks.Feedback.Search.gateAt ..
  have outLive:v2 H=(result L A ds).1:=(same H (by omega) (Or.inr end_)).trans part.1.live
  have outside (j:ℕ) (lo:0<j) (hi:j<z):out j=m j:=by
    rw [one,if_neg (by omega)];exact (same j (by omega) (Or.inl hi)).trans (part.2 j (by omega))
  simp only [runRound,Family.rows,rows_append]
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_,?_,?_⟩,outside⟩
  · exact ((one 0).trans (if_pos rfl)).trans (congrArg₂ (· || ·) outLive carry)
  · exact ((one H).trans (if_neg (by omega))).trans outLive
  · intro i hi;change out (H+1+i:ℕ)=_
    rw [one,if_neg (by omega)];exact (same _ (by omega) (Or.inr (by omega))).trans (part.1.mask i hi)
  · intro i hi j hj;apply Eq.trans _ (raw.terms i hi j hj)
    have begin_:=fit.termsStart;have stop:=fit.termsEnd;have bound:=RankReduction.Physical.GateQueries.within (l.table_.eval v) (occurrences L).length n i j hi hj
    exact outside _ (by omega) (bound.trans_le stop)
  · intro i hi;have begin_:=fit.allowStart;have stop:=fit.allowEnd
    exact (outside _ (by omega) (by change _<p.eval v;omega)).trans (raw.allow i hi)
  · intro i hi;have ix:=fit.onePos
    exact ((one _).trans (if_neg (by change l.ones.eval v+i≠0;omega))).trans (next_.first_ i hi)
  · intro i hi;have ix:=fit.twoPos
    exact ((one _).trans (if_neg (by change l.twos.eval v+i≠0;omega))).trans (next_.second i hi)

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Search
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Search.processed
