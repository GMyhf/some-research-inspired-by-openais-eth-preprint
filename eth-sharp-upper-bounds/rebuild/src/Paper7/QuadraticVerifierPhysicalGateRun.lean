import Paper7.QuadraticVerifierPhysicalGateState
import Paper7.QuadraticVerifierPhysicalGateRecords

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def yStart (e : Board k) (dest : Term k):=dest.plus (e.G.times (stepWidth e.B))
def stack (e : Board k) (dest : Term k):=(yStart e dest).plus e.W
def port (e : Board k) (dest : Term k):=(stack e dest).plus ((.constant 6:Term k).times e.G)
def ins (e : Board k) (dest : Term k) (v : Fin k→ℕ):(yStart e dest).eval v=dest.eval v+e.G.eval v*(6+2*e.B.eval v):=by
  simp only [yStart,Term.plus,Term.eval,Bin.eval,Term.times_value,stepWidth_value]
def sp (e : Board k) (dest : Term k) (v : Fin k→ℕ):(stack e dest).eval v=(yStart e dest).eval v+e.W.eval v:=rfl
def spEnd (e : Board k) (dest : Term k) (v : Fin k→ℕ):(port e dest).eval v=(stack e dest).eval v+6*e.G.eval v:=by
  simp only [port,Term.plus,Term.eval,Bin.eval,Term.times_value]

def stage (e : Board k) (row a b d : Term k):Family k:=
  .seq (paint e.T e.G e.W e.B e.matrix_ e.first_ row a b d)
    (.seq (assign e.W a b (yStart e d)) (ExplicitFile.process e.W e.G e.B (stack e d) (yStart e d) d))

def Source.patched (s : Source w g) (row a b : ℕ):=table s.program (replacement s.cut (fun j=>light a b (w+j)) row)
def Source.values (s : Source w g) (row a b : ℕ):=(s.patched row a b).run (Op.value (fun j=>light a b j.val))

theorem stage_run (e : Board k) (row a b d : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (s : Source w g)
    (dim : s.Dimensions e v) (fit : e.Fits v (d.eval v)) (raw : s.Loaded e v m):
    let out:=rows 0 m ((stage e row a b d).rows v)
    (∀j : Fin g,out (ExplicitFile.index_ ((stack e d).eval v) g j.val)=s.values (row.eval v) (a.eval v) (b.eval v) j) ∧
      agree (d.eval v) out m:=by
  let y:=yStart e d;let st:=stack e d
  let F:=paint e.T e.G e.W e.B e.matrix_ e.first_ row a b d
  let A:=assign e.W a b y;let H:=ExplicitFile.process e.W e.G e.B st y d
  let m1:=rows 0 m (F.rows v);let m2:=rows 0 m1 (A.rows v)
  have w_:=dim.inputs;have g_:=dim.gates;have y_:y.eval v=d.eval v+g*(6+2*e.B.eval v):=by rw [ins,g_]
  have st_:st.eval v=y.eval v+w:=by change y.eval v+e.W.eval v=_;rw [w_]
  have p1:=rewritten e.T e.G e.W e.B e.matrix_ e.first_ row a b d v m s.program s.cut dim.cuts g_ fit.mat raw.rank
    (g_ ▸ fit.block) raw.table_
  have sheet:view m1 (d.eval v) (g*(6+2*e.B.eval v))=Code.block (e.B.eval v) (s.patched (row.eval v) (a.eval v) (b.eval v)):=by
    change _=Code.block _ (table _ _) at ⊢
    simpa only [w_] using p1.1
  have p2:=assigned e.W a b y v m1
  have actual:=executed e.W e.G e.B st y d v m2 (s.patched (row.eval v) (a.eval v) (b.eval v))
    (fun i=>light (a.eval v) (b.eval v) i.val) w_ g_ dim.cap (by omega) (by omega)
    ((view_stable _ _ _ _ _ p2.2 (by rw [y_])).trans sheet) (fun i=>p2.1 i.val (w_ ▸ i.isLt))
  change (∀j : Fin g,rows 0 m ((Family.seq F (.seq A H)).rows v) _=_) ∧ agree _ (rows 0 m ((Family.seq F (.seq A H)).rows v)) m
  simp only [Family.rows,rows_append]
  exact ⟨actual.1,fun i hi=>(actual.2 i (by omega)).trans ((p2.2 i (by omega)).trans (p1.2 i hi))⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.stage_run
