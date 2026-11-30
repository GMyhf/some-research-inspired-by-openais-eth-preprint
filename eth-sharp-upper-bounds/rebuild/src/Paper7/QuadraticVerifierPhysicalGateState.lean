import Paper7.QuadraticVerifierPhysicalGatePort
import Paper7.QuadraticVerifierPhysicalGateSource

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter

structure Source (w g : ℕ) where
  program : Program (Gate (Fin w)) g
  output : Fin g
  cut : Fin g→Bool

structure Board (k : ℕ) where
  W : Term k
  G : Term k
  T : Term k
  B : Term k
  first_ : Term k
  output : Term k
  names_ : Term k
  matrix_ : Term k

structure Source.Dimensions (s : Source w g) (e : Board k) (v : Fin k→ℕ):Prop where
  inputs : e.W.eval v=w
  gates : e.G.eval v=g
  cuts : e.T.eval v=SelectedIndex.count s.cut
  cap : w+g≤2^e.B.eval v

structure Board.Fits (e : Board k) (v : Fin k→ℕ) (n : ℕ):Prop where
  block : e.first_.eval v+e.G.eval v*(6+2*e.B.eval v)≤n
  out : e.output.eval v+e.B.eval v≤n
  names : e.names_.eval v+e.T.eval v*e.B.eval v≤n
  mat : e.matrix_.eval v+e.T.eval v*e.G.eval v≤n

structure Source.Loaded (s : Source w g) (e : Board k) (v : Fin k→ℕ) (m : ℤ→Bool):Prop where
  table_ : view m (e.first_.eval v) (g*(6+2*e.B.eval v))=Code.block (e.B.eval v) (table s.program (fun _=>none))
  output : ExplicitAddress.numeric m (e.output.eval v) (e.B.eval v)=w+s.output.val
  labels : ∀i<e.T.eval v,ExplicitAddress.numeric m (e.names_.eval v+i*e.B.eval v) (e.B.eval v)=name s.cut i
  rank : Ranked m (e.matrix_.eval v) (e.T.eval v) (e.G.eval v) (name s.cut)

theorem limit (a n t i : ℕ) (h : i<t):a+i*n+n≤a+t*n:=by
  have z:=Nat.mul_le_mul_right n h;rw [Nat.succ_mul] at z;omega

theorem view_stable (a n b : ℕ) (m p : ℤ→Bool) (h : agree b p m) (cap : a+n≤b):view p a n=view m a n:=by
  apply view_congr;intro j hj;exact h _ (by omega)

theorem Source.Loaded.stable (s : Source w g) (e : Board k) (v : Fin k→ℕ) (m p : ℤ→Bool) (b : ℕ)
    (dim : s.Dimensions e v) (fits : e.Fits v b) (old : s.Loaded e v m) (same : agree b p m):
    s.Loaded e v p:=by
  constructor
  · exact (view_stable _ _ _ _ _ same (dim.gates ▸ fits.block)).trans old.table_
  · exact (ExplicitStack.number_stable _ _ _ _ _ same fits.out).trans old.output
  · exact fun i hi=>(ExplicitStack.number_stable _ _ _ _ _ same ((limit _ _ _ _ hi).trans fits.names)).trans (old.labels i hi)
  · exact fun i hi j hj=>(same _ ((within _ _ _ _ _ hi hj).trans_le fits.mat)).trans (old.rank i hi j hj)

def Board.lift (e : Board k):Board (k+1):=⟨e.W.up,e.G.up,e.T.up,e.B.up,e.first_.up,e.output.up,e.names_.up,e.matrix_.up⟩
theorem Source.Dimensions.lift (s : Source w g) (e : Board k) (v : Fin k→ℕ) (i : ℕ) (h : s.Dimensions e v):
    s.Dimensions e.lift (CounterCode.Stmt.Emitter.extend v i):=by
  exact ⟨(Term.lifted ..).trans h.inputs,(Term.lifted ..).trans h.gates,(Term.lifted ..).trans h.cuts,by simpa only [Board.lift,Term.lifted] using h.cap⟩
theorem Board.Fits.lift (e : Board k) (v : Fin k→ℕ) (i b : ℕ) (h : e.Fits v b):e.lift.Fits (CounterCode.Stmt.Emitter.extend v i) b:=by
  exact ⟨by simpa only [Board.lift,Term.lifted] using h.block,by simpa only [Board.lift,Term.lifted] using h.out,
    by simpa only [Board.lift,Term.lifted] using h.names,by simpa only [Board.lift,Term.lifted] using h.mat⟩
theorem Source.Loaded.lift (s : Source w g) (e : Board k) (v : Fin k→ℕ) (i : ℕ) (m : ℤ→Bool) (h : s.Loaded e v m):s.Loaded e.lift (CounterCode.Stmt.Emitter.extend v i) m:=by
  exact ⟨by simpa only [Board.lift,Term.lifted] using h.table_,by simpa only [Board.lift,Term.lifted] using h.output,
    by simpa only [Board.lift,Term.lifted] using h.labels,by simpa only [Board.lift,Term.lifted] using h.rank⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.Source.Loaded.stable
