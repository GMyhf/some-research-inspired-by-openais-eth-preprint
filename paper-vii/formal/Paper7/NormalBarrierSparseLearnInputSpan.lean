import Paper7.NormalBarrierSparseBudgetParser
import Paper7.NormalBarrierSparseLearnBranches

noncomputable section
namespace Paper7.NormalBarrier.SparseLearner.Loader
open CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File CircuitBlocks.Boundary.Emit PermissionExposedPublicPowers
open NativeDfsNetwork.Directory.File.Named
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open NativeDfsControl.Files (tally)
def digits (t:ℕ):=Fields.unary (SparseBudget.bits t).length++SparseBudget.bits t
def info (C:Circuit (Fin w)) (t:ℕ):=NativeDfsControl.Files.pair (tally w)
  (NativeDfsControl.Files.pair (tally (SparsePhysical.radius w t)) (LowWeight.Physical.sourceFile C))
def envelope (C:Circuit (Fin w)) (t:ℕ):=NativeDfsControl.Files.pair (digits t) (info C t)

def span (W G B:Term k):=(succT W).plus (CircuitBlocks.Feedback.Search.Raw.size G B)
def finish (N W B G:Term k):Plan k:=
  let V:=span W G B;let m:=N.minus V
  let raw:=.seq (unaryBits m) (interval V m)
  let cs:=paired (interval (.constant 0) V) (literal [])
  paired raw (paired (many W true) (paired (many (SparseBudget.level N W B G) true) cs))

theorem emitted (C:Circuit (Fin w)) (t:ℕ) (N W B G:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U:ℕ)
    (wi:W.eval v=w) (gd:G.eval v=C.gates) (width_:B.eval v=Code.width w C.gates)
    (h:SparseBudget.Data m (N.eval v) w C.gates (Code.width w C.gates) (Nat.log 2 t) (Code.write C))
    (whole:view m 0 (SparseBudget.listed C t).length=SparseBudget.listed C t)
    (money:N.eval v+1≤U) (room:N.eval v≤cap):
    text_ U m cap (finish N W B G) v=envelope C t:=by
  let V:=span W G B;let M:=N.minus V;let q:=ExplicitFile.word C;let ts:=SparseBudget.bits t;let k:=SparsePhysical.radius w t
  have l:(CircuitBlocks.Feedback.Search.Raw.size G B).eval v=(Code.write C).length:=by
    rw [CircuitBlocks.Feedback.Search.Raw.size_value,gd,width_,←h.size_]
  have span_:V.eval v=q.length:=by
    change W.eval v+1+(CircuitBlocks.Feedback.Search.Raw.size G B).eval v=_
    rw [wi,l];simp [q,ExplicitFile.word,ResidueSegments.unary_length]
  have words:q.length=w+1+(Code.write C).length:=by simp [q,ExplicitFile.word,ResidueSegments.unary_length]
  have total:=h.length_;have marks:ts.length=Nat.log 2 t+1:=SparseBudget.marks t
  have sz:N.eval v=q.length+ts.length:=by omega
  have tail_:M.eval v=ts.length:=by change N.eval v-V.eval v=ts.length;omega
  have radius_:(SparseBudget.level N W B G).eval v=k:=by
    rw [SparseBudget.level,SparseBudget.clip_value]
    change min (W.eval v) (N.eval v-(W.eval v+1+(CircuitBlocks.Feedback.Search.Raw.size G B).eval v)-1)=_
    rw [wi,l,total];change min w _=min w (Nat.log 2 t);congr 1;omega
  obtain ⟨source,rest⟩:=view_split m 0 q ts whole
  rw [Nat.zero_add] at rest
  have front:=interval_ (.constant 0) V U v m cap (by omega) (by change 0+V.eval v≤cap;omega)
  have rear:=interval_ V M U v m cap (by omega) (by omega)
  rw [span_] at front;rw [span_,tail_] at rear
  have ready:text_ U m cap (.seq (unaryBits M) (interval V M)) v=digits t:=by
    change text_ U m cap (unaryBits M) v++text_ U m cap (interval V M) v=_
    rw [unary_bits _ _ _ _ _ (by omega),tail_,rear];exact congrArg (Fields.unary ts.length++·) rest
  have original:text_ U m cap (paired (interval (.constant 0) V) (literal [])) v=LowWeight.Physical.sourceFile C:=by
    rw [makes_pair,front,literal_];exact congrArg (fun a=>NativeDfsControl.Files.pair a []) source
  have kw:k≤w:=min_le_left ..
  change text_ U m cap (paired (.seq (unaryBits M) (interval V M)) (paired (many W true)
    (paired (many (SparseBudget.level N W B G) true) (paired (interval (.constant 0) V) (literal []))))) v=_
  rw [makes_pair,ready,makes_pair,makes_pair,many_ _ _ _ _ _ _ (by omega),many_ _ _ _ _ _ _ (by omega),wi,radius_,original]
  rfl

end Paper7.NormalBarrier.SparseLearner.Loader
#print axioms Paper7.NormalBarrier.SparseLearner.Loader.emitted

