import Paper7.CircuitBlocksBoundaryArrays
import Paper7.CircuitBlocksBoundaryOrdinals

namespace Paper7.CircuitBlocks.Boundary.Source
open CircuitLanguages.Relativized NativeBinary
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter Flat

theorem Board.flat_read {m : ℤ→Bool} {base r c : ℕ} {f : ℕ→ℕ→Bool} (board:Board m base r c f):
    ∀i<r*c,m (base+i:ℕ)=Ordinal.flat c f i:=by
  intro i hi
  have pos:0<c:=by
    by_contra! zero
    have eq:c=0:=by omega
    simp only [eq,Nat.mul_zero,Nat.not_lt_zero] at hi
  have row:i/c<r:=(Nat.div_lt_iff_lt_mul pos).mpr hi
  have hit:=board (i/c) row (i%c) (Nat.mod_lt i pos)
  have where_:i/c*c+i%c=i:=by simpa only [Nat.mul_comm (i/c) c] using (Nat.div_add_mod i c)
  simpa only [Nat.add_assoc,where_,Ordinal.flat] using hit

def span (t : Term k):=(t.plus (.constant 1)).times (t.plus (.constant 1))
def endRank (a n : Term k):=a.plus (span n)
theorem rank_end (a n : Term k) (v : Fin k→ℕ):(endRank a n).eval v=a.eval v+(n.eval v+1)*(n.eval v+1):=by
  change a.eval v+(span n).eval v=_;rw [span,Term.times_value];rfl
def rankBook (source dest n : Term k):Family k:=CompactRank.rows_ source dest n (endRank dest n)
def RankBoard (m : ℤ→Bool) (a n : ℕ) (f : ℕ→Bool):Prop:=
  Board m a (n+1) (n+1) (fun i j=>decide (CompactRank.count f i=j))

theorem rank_written (S A N : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (f : ℕ→Bool)
    (source:∀i<N.eval v,m (S.eval v+i:ℕ)=f i) (fits:S.eval v+N.eval v≤A.eval v):
    let out:=rows 0 m ((rankBook S A N).rows v)
    RankBoard out (A.eval v) (N.eval v) f ∧ agree (A.eval v) out m:=by
  let n:=N.eval v;let a:=A.eval v;let out:=rows 0 m ((rankBook S A N).rows v)
  have run_:=CompactRank.computed S A N (endRank A N) v m f source fits (by rw [rank_end,one_mul])
  change agree (a+(n+1)*(1*(n+1))) out (CompactRank.model m a n f) at run_
  constructor
  · intro i hi j hj;have hit:=Cuboid.view_cell m a 1 (n+1) (fun t _ l=>decide (CompactRank.count f t=l)) i 0 j (by decide) hj
    have hd:index a 1 (n+1) i 0 j=a+i*(n+1)+j:=by unfold index;ring
    rw [hd] at hit
    exact (run_ _ ((within a (n+1) (n+1) i j hi hj).trans_le (by rw [one_mul]))).trans hit
  · intro i hi;have old:=Cuboid.view_before m a 1 (n+1) (fun t _ j=>decide (CompactRank.count f t=j)) i hi
    exact (run_ _ (by omega)).trans old.symm

end Paper7.CircuitBlocks.Boundary.Source
#print axioms Paper7.CircuitBlocks.Boundary.Source.rank_written

