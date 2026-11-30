import Paper7.CircuitBlocksSparseCSPScopeWords
import Paper7.CircuitBlocksLocalFlagFiles
import Paper7.CircuitBlocksHybridSource

/-! Construct the ownership, dependency, port and rank boards on a real
work tape. The input holds only the original raw scope records and the requested
vertex's actual physical port word. -/
noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP.Reader
open Boundary Boundary.Source Boundary.BlockEntry Boundary.Deployment
open NativeBinary CircuitEncoding NativeDfsControl NativeDfsControl.Files CircuitLanguages.Preparation
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionBareRecordRelation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def S:Term 7:=.var 0
def W:Term 7:=.var 1
def G:Term 7:=.var 2
def K:Term 7:=.var 3
def B:Term 7:=.var 4
def J:Term 7:=.var 5
def I:Term 7:=.var 6
def U:Term 7:=W.plus G
def limit:Term 7:=U.plus (.constant 1)
def N:Term 7:=S.plus limit
def D:Term 7:=afterGrid N U K
def P:Term 7:=resultsAt N W G K
def marksAt:Term 7:=afterGrid P U K
def R:Term 7:=marksAt.plus U
def cap:Term 7:=endRank R U
def pre:Family 7:=.seq (stage N W G K B) (.seq (project U K P J marksAt) (rankBook marksAt R U))
def display:Plan 7:=scopePlan I W U K J N D R S

def plain (x:Shape):=sourceFile x.owners x.program x.partition.output
def fields (x:Shape) (j:Fin x.v):Fin 7→ℕ:=![ (plain x).length,x.w,x.g,x.b,Code.width x.w x.g,j.val,x.I]

theorem original_cells (xs : List Bool) (Y : Fin n→Bool) :
    agree xs.length (memory (xs++List.ofFn Y)) (memory xs) ∧
    ∀i : Fin n,memory (xs++List.ofFn Y) (xs.length+i.val:ℕ)=Y i := by
  have l : (xs++List.ofFn Y).length=xs.length+n := by simp
  constructor
  · intro z hz
    have large : z<(xs++List.ofFn Y).length := by omega
    have t:=memory_at (xs++List.ofFn Y) ⟨z,large⟩
    have old:=memory_at xs ⟨z,hz⟩
    exact t.trans ((by simp only [List.get_eq_getElem,List.getElem_append_left hz] :
      (xs++List.ofFn Y).get ⟨z,large⟩=xs.get ⟨z,hz⟩).trans old.symm)
  · intro i
    have t:=memory_at (xs++List.ofFn Y) ⟨xs.length+i.val,by have := i.isLt;omega⟩
    exact t.trans (by simp [List.get_eq_getElem,List.getElem_append_right])

theorem measured (x:Shape) (j:Fin x.v) (Y:Fin (arity x.owners x.program (x.predicateBlock j))→Bool) :
    let v:=fields x j
    let raw:=plain x++List.ofFn Y
    text_ (limit.eval v) (rows 0 (memory raw) (pre.rows v)) (cap.eval v) display v=
      x.ordered j (fun q=>Y (portOrder x.owners x.program _ q)) := by
  let v:=fields x j
  let raw:=plain x++List.ofFn Y
  let m:=memory raw
  let u:=x.w+x.g
  let home:=x.predicateBlock j
  let a:=rows 0 m ((stage N W G K B).rows v)
  let b:=rows 0 a ((project U K P J marksAt).rows v)
  let c:=rows 0 b ((rankBook marksAt R U).rows v)
  have uh:U.eval v=u:=rfl
  have len:N.eval v=(plain x).length+(u+1):=rfl
  have dh:D.eval v=N.eval v+u*x.b:=after_value ..
  have ph:P.eval v=D.eval v+x.g*u+u*x.b:=by
    change (afterGrid (afterGrid D G U) U K).eval v=_
    rw [after_value,after_value];rfl
  have mh:marksAt.eval v=P.eval v+u*x.b:=after_value ..
  have rh:R.eval v=marksAt.eval v+u:=rfl
  have ch:cap.eval v=R.eval v+(u+1)*(u+1):=rank_end ..
  have fit : x.b≤2^Code.width x.w x.g := by have z:=Code.room x.w x.g;have h:=x.partition.labels;change x.b≤x.w+x.g at h;omega
  obtain ⟨orig,packet_⟩:=original_cells (plain x) Y
  obtain ⟨first,keep1⟩:=original_bytes N W G K B v x.owners x.program x.partition.output m rfl rfl rfl rfl fit
    (by change (plain x).length≤N.eval v;rw [len];omega) orig
  have analysis : Analysis x.owners x.program a (N.eval v) (D.eval v) ((afterGrid D G U).eval v) (P.eval v):=first
  obtain ⟨mark,keep2⟩:=projected U K P J marksAt v a (pinned x.owners x.program) (x.predicateBlock j).isLt mh.ge analysis.pins
  have rankInput : ∀i<U.eval v,b (marksAt.eval v+i:ℕ)=marks x.owners x.program home i:=mark
  obtain ⟨rank,keep3⟩:=rank_written marksAt R U v b (marks x.owners x.program home) rankInput rh.ge
  have conserved : agree (marksAt.eval v) c a:=fun i hi=>(keep3 i (by omega)).trans (keep2 i hi)
  have unchanged : agree (N.eval v) c m:=fun i hi=>(conserved i (by omega)).trans (keep1 i hi)
  have own:=analysis.owners.retain (by change N.eval v+u*x.b≤marksAt.eval v;omega) conserved
  have dep:=analysis.reads.retain (by change D.eval v+x.g*u≤marksAt.eval v;omega) conserved
  have readY (i:Fin (arity x.owners x.program home)) : c (S.eval v+i.val:ℕ)=Y i := by
    have hi:=i.isLt;have maximum:=Ordinal.bound (marks x.owners x.program home) u
    change i.val<CircuitLanguages.Relativized.CompactRank.count (marks x.owners x.program home) u at hi
    exact (unchanged ((plain x).length+i.val) (by omega)).trans (packet_ i)
  simp only [pre,Family.rows,rows_append]
  change text_ (limit.eval v) c (cap.eval v) display v=_
  apply spelled I W U K J N D R S v c _ _ x j Y rfl rfl rfl rfl rfl
  · change x.I≤x.w+x.g+1;dsimp [Shape.g];omega
  · change N.eval v+u*x.b≤cap.eval v;omega
  · change D.eval v+x.g*u≤cap.eval v;omega
  · exact ch.ge
  · change (plain x).length+(u+1)≤cap.eval v;omega
  · exact own
  · exact dep
  · exact rank
  · exact readY

end Paper7.CircuitBlocks.SparseCSP.Reader
#print axioms Paper7.CircuitBlocks.SparseCSP.Reader.measured
