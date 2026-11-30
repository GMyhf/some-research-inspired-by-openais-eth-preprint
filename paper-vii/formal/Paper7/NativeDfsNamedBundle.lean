import Paper7.NativeDfsDirectoryOriginal
import Paper7.NativeDfsSavedCallback

/-! Expose the actual reference-row width and the measured byte length
of the generated child. These unary fields permit ordinary continuation
code to recover both banks from the returned file alone. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Directory.File.Named
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable
open NativeGraphLabels NativeGraphMeasure NativeGraphTrial NativeGraphCounter NativeBinary NativeDfsNetwork.Scan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def ones (n:Term k):Plan k:=times n (literal [true])
def unaryBits (n:Term k):Plan k:=.seq (ones n) (literal [false])
def paired (p q:Plan k):Plan k:=.seq (expand (fun _=>[true]) p) (.seq (literal [false]) (.seq p q))
def program:Plan 10:=.seq (unaryBits Scan.limit) (paired completeFile owners)

theorem unary_bits (n:Term k) (U:ℕ) (m:ℤ→Bool) (cap:ℕ) (v:Fin k→ℕ) (small:n.eval v≤U):
    text_ U m cap (unaryBits n) v=Fields.unary (n.eval v):=by
  change text_ U m cap (times n (literal [true])) v++text_ U m cap (literal [false]) v=_
  rw [repeat_ _ _ _ _ _ _ small,literal_];simp only [literal_,←List.map_eq_flatMap]
  simp [Fields.unary]

theorem makes_pair (p q:Plan k) (U:ℕ) (m:ℤ→Bool) (cap:ℕ) (v:Fin k→ℕ):
    text_ U m cap (paired p q) v=Relativized.Counter.Tagged.pairWord (text_ U m cap p v) (text_ U m cap q v):=by
  simp only [paired,text_,expanded,literal_,Relativized.Counter.Tagged.pairWord,Fields.unary,←List.map_eq_flatMap,List.map_const',
    List.append_assoc]

def geometry (x:Fin E→Fin V) (y:Fin E→Fin H) (D:Fin a) (g:Fin 64) (next:ℕ):List Bool:=
  let r:=rowGroup x y D;let c:=colGroup x y D
  Fields.bits (RawFamily.binarySource (by decide:4≤252)
    (NativeGraphMeasure.values (childE x y r c g) (childV r c g) (packets (graphTag x y a)) next) (childBytes x y D g))

def data (x:Fin E→Fin V) (y:Fin E→Fin H) (d:Fin a) (g:Fin 64) (next:ℕ):List Bool:=
  Fields.unary (sum_ E V H a)++Relativized.Counter.Tagged.pairWord (geometry x y d g next)
    (directory (sum_ E V H a) x y d g)

attribute [local irreducible] NativeGraphProgram.whole sourceFile prefixTables surveyGraph
set_option maxHeartbeats 500000 in
theorem written_ (x:Fin E→Fin V) (y:Fin E→Fin H) (Y X:Fin E→Bool) (D:Fin a) (g:Fin 64) (next:ℕ)
    (we:W a≤E+1) (density:packets (graphTag x y a)≤3*E) (bounded:next≤E):
    let t:=coord E V H a D.val g.val next;let m:=rows 0 (memory (rawEdges x y Y X)) (kernel.rows t)
    text_ (Scan.limit.eval t) m (room.eval t) program t=data x y D g next:=by
  let t:=coord E V H a D.val g.val next;let m:=rows 0 (memory (rawEdges x y Y X)) (kernel.rows t)
  let U:=Scan.limit.eval t;let C:=room.eval t;let gs:=geometry x y D g next
  have input:text_ U m C completeFile t=gs:=kernel_writes x y Y X D g next we density bounded
  have all_:text_ U m C bundle t=Scratch.Map.record gs++directory (sum_ E V H a) x y D g:=
    written x y Y X D g next we density bounded
  change text_ U m C (expand (fun b=>[true,b]) completeFile) t++(text_ U m C (literal [false]) t++text_ U m C owners t)=_ at all_
  rw [expanded,input,literal_] at all_
  have same:Scratch.Map.record gs++text_ U m C owners t=Scratch.Map.record gs++directory (sum_ E V H a) x y D g:=by
    simpa only [Scratch.Map.record,Scratch.Map.pairs,List.append_assoc] using all_
  have refs:=List.append_cancel_left same
  have bound:Scan.limit.eval t=sum_ E V H a:=by simp only [Scan.limit,t,coord,Term.lifted];exact budget_ ..
  change text_ U m C (unaryBits Scan.limit) t++text_ U m C (paired completeFile owners) t=_
  rw [unary_bits _ _ _ _ _ le_rfl,makes_pair,input,refs,bound];rfl

end Paper7.NativeDfsNetwork.Directory.File.Named
#print axioms Paper7.NativeDfsNetwork.Directory.File.Named.written_
