import Paper7.DNNFOriginalPublicEdgeJob
import Paper7.WordMultiTapeRectangularRows

/-! All candidate edge stages of every normalized row are actually
computed. The rectangular loop retains every earlier difference and
partial bag for subsequent record selection. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Interpreter
open Origins

def Geometry.edgeSweep (g : Geometry d):=Family.each g.rowTotal (.each (g.width.plus (.constant 1)).up g.pairJob)
def Geometry.afterEdges (g : Geometry d):=g.afterBanks.plus ((g.rowTotal.times (g.width.plus (.constant 1))).times g.tile)
def Geometry.nameProgram (g : Geometry d):=Family.seq g.program (.seq g.routeBanks g.edgeSweep)

def AllStages (g : Geometry d) (v : Fin d→ℕ) (s : Shape (Fin m)) (w : ℕ) (out : ℤ→Bool):=
  ∀i<Operand.rowCount (postorder s).length w,∀h≤w,ResultAt out s w i h (windowAt (g.afterBanks.eval v) w (addressWidth m) (i*(w+1)+h))

theorem run_stages {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (good : Proper s F w)
    (seed : ℤ→Bool) (cache : RoutedAt g v s w seed) :
    let out:=rows 0 seed (g.edgeSweep.rows v)
    agree (g.afterBanks.eval v) out seed ∧ AllStages g v s w out:=by
  let I:=Operand.rowCount (postorder s).length w
  let J:=w+1
  let costs:=windowAt (g.afterBanks.eval v) w (addressWidth m)
  let queue (i h : ℕ):=g.pairJob.rows (extend (extend v i) h)
  let pred (i h : ℕ) (out : ℤ→Bool):=ResultAt out s w i h (costs (i*J+h))
  have rowCount:g.rowTotal.eval v=I:=by
    simp only [Geometry.rowTotal,Term.times_value,Term.plus,Term.eval,Bin.eval,geo.events,geo.width,I,Operand.rowCount]
  have events:g.edgeSweep.rows v=Windowed.batch (fun i=>Windowed.batch (queue i) J) I:=by
    simp only [Geometry.edgeSweep,Family.rows,Windowed.batch,queue,Term.lifted,Term.plus,Term.eval,Bin.eval,rowCount,geo.width,J]
  have first:costs 0=g.afterBanks.eval v:=by simp only [costs,windowAt,Nat.zero_mul,Nat.add_zero]
  have batch:=Windowed.rectangle queue I J costs (windows_sorted ..) pred seed (by
    intro i _ h _ x y keep local_
    exact kept_result x y _ w i h local_ keep) (by
    intro i hi h hh old data
    have before:agree (g.afterBanks.eval v) old seed:=by rw [←first];exact data
    exact edge_job g geo good i h hi (Nat.le_of_lt_succ hh) seed old cache before)
  rw [first] at batch
  dsimp only;rw [events]
  exact ⟨batch.1,fun i hi h hh=>batch.2 i hi h (Nat.lt_succ_of_le hh)⟩

theorem complete_stages {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (v : Fin d→ℕ)
    (w : ℕ) (geo : Exact g v s F w) (good : Proper s F w) (old : ℤ→Bool)
    (raw : agree (8*g.size.eval v) old (NativeBinary.memory (bytes (PrefixFile.envelope s F w)))) :
    let orig:=rows 0 old (g.program.rows v)
    let seed:=rows 0 orig (g.routeBanks.rows v)
    let out:=rows 0 old (g.nameProgram.rows v)
    agree (g.output.eval v) out orig ∧ agree (g.afterBanks.eval v) out seed ∧ AllStages g v s w out:=by
  let orig:=rows 0 old (g.program.rows v)
  let seed:=rows 0 orig (g.routeBanks.rows v)
  have data:=joint g v s F w geo old raw
  obtain ⟨saved,cache⟩:=routed g geo good data
  obtain ⟨kept,all_⟩:=run_stages g geo good seed cache
  have upto:g.output.eval v≤g.afterBanks.eval v:=(show g.output.eval v≤g.parents.eval v from Nat.le_add_right ..).trans (Nat.le_add_right ..)
  simp only [Geometry.nameProgram,Family.rows,Flat.rows_append]
  exact ⟨fun k hk=>(kept k (hk.trans_le upto)).trans (saved k hk),kept,all_⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.complete_stages
