import Paper7.CircuitBlocksBoundaryOperands
import Paper7.DNNFOriginalPublicOriginLogic

namespace Paper7.CircuitBlocks.Boundary.Source
open NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def Board (m : ℤ→Bool) (a r c : ℕ) (f : ℕ→ℕ→Bool):Prop:=∀i<r,∀j<c,m (a+i*c+j:ℕ)=f i j
theorem Board.retain {m old : ℤ→Bool} {a r c n : ℕ} {f : ℕ→ℕ→Bool} (data_:Board old a r c f)
    (fit:a+r*c≤n) (same:agree n m old):Board m a r c f:=by
  intro i hi j hj;exact (same _ ((within a r c i j hi hj).trans_le fit)).trans (data_ i hi j hj)
def cell (A C I J : Term k):Formula k:=.bit (numbered A C I J)
theorem at_cell (A C I J : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (dst a r c i j : ℕ) (f : ℕ→ℕ→Bool)
    (a_:A.eval v=a) (c_:C.eval v=c) (i_:I.eval v=i) (j_:J.eval v=j) (hi:i<r) (hj:j<c)
    (room:a+r*c≤dst) (data_:Board m a r c f):(cell A C I J).Yields v m dst (f i j):=by
  have eq:(numbered A C I J).eval v=a+i*c+j:=by rw [numbered_value,a_,c_,i_,j_]
  apply bit_yields
  · rw [eq];exact (within a r c i j hi hj).trans_le room
  · rw [eq];exact data_ i hi j hj

def storeGrid (R C H : Term k) (f : Formula (k+2)):Family k:=
  grid R C (f.source (numbered H.up.up C.up.up (line k) (col k)))

theorem stored_grid (R C H : Term k) (f : Formula (k+2)) (v : Fin k→ℕ) (m : ℤ→Bool) (pred : ℕ→ℕ→Bool)
    (draw:∀i<R.eval v,∀j<C.eval v,f.Yields (inside v i j) m (H.eval v) (pred i j)):
    Frames m (H.eval v) (C.eval v) (R.eval v) pred (rows 0 m ((storeGrid R C H f).rows v)):=by
  apply built;intro i hi j hj old same
  let e:=inside v i j;let A:=numbered H.up.up C.up.up (line k) (col k)
  have dest:A.eval e=H.eval v+i*C.eval v+j:=by simp only [A,e,numbered_value,twice,li,co]
  have val:=draw i hi j hj
  have code:=ResidueVerdict.formula (H.eval v) f A e m val.1 (by rw [dest];omega) old same
  rw [val.2] at code;simpa only [dest] using code

end Paper7.CircuitBlocks.Boundary.Source
#print axioms Paper7.CircuitBlocks.Boundary.Source.stored_grid

