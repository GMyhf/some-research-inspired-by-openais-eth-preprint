import Paper7.GlobalParityPaddedRequest
import Paper7.GlobalParityJoinedVerifier

/-! One precomputable, physically printed original query for each
actual field point and dual coefficient word. The private word drives
both the power and the originally supplied ordinary verification. -/
noncomputable section
namespace Paper7.GlobalParityFilteredRequest
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerWords GlobalParityTowerPower GlobalParityFieldArithmetic
open PermissionFixedPhysicalMap QuadraticVerifier.RankReduction.Tape NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
structure Datum (M P:Term d) where
  v:Fin d→ℕ
  level:ℕ
  size_:M.eval v=width level
  point:(tower level).K
  mask:Word level
  pre:List Bool
  length_:P.eval v=pre.length
def pub {M P:Term d} (I:Datum M P):List Bool:=GlobalParityJoinedVerifier.public_ I.level I.point I.mask I.pre
def sourceFile {M P:Term d} (hk:d≤123) (I:Datum M P):=NativeBoolean.ParameterStream.binarySource hk I.v (pub I)
def publicLength (M P:Term d):=(M.plus M).plus P
def public_ (M P:Term d) (I:Datum M P):GlobalParityPaddedRequest.Public (publicLength M P):=
  ⟨I.v,pub I,by
    change M.eval I.v+M.eval I.v+P.eval I.v=(GlobalParityJoinedVerifier.public_ I.level I.point I.mask I.pre).length
    simp only [GlobalParityJoinedVerifier.public_,List.length_append,inputWord,dualBits,List.length_ofFn,I.size_,I.length_]⟩
def accept {M P:Term d} (V:Family k) (args:Fin k→Term d) (N y:Term d) (I:Datum M P) (x:Fin (N.eval I.v)→Bool):Bool:=
  rows 0 (memory (I.pre++List.ofFn x)) (V.rows (Family.Window.args args I.v)) (y.eval I.v)
def filteredCount {M P:Term d} (V:Family k) (args:Fin k→Term d) (N y:Term d) (I:Datum M P):=
  Nat.card {x:Fin (N.eval I.v)→Bool//(bit (dual I.level I.mask (I.point^exponent (List.ofFn x).reverse)) && accept V args N y I x)=true}
theorem original (V:Family k) (args:Fin k→Term d) (hk:d≤123) (M P N y:Term d):
    ∃q:Datum M P→Input,Computed (sourceFile hk) q ∧ ∀I,GlobalParityWholeRequest.Answers (q I) (filteredCount V args N y I):=by
  let F:=GlobalParityJoinedVerifier.program V args M P N y
  let o:=GlobalParityJoinedVerifier.output M P N
  obtain ⟨f,⟨D,p,C,e,m⟩,works⟩:=GlobalParityPaddedRequest.requested F hk (publicLength M P) N o
  refine ⟨fun I=>f (public_ M P I),⟨D,p,C,e,fun I=>m (public_ M P I)⟩,?_⟩;intro I
  have card_:Nat.card {x:Fin (N.eval I.v)→Bool//rows 0 (memory (pub I++List.ofFn x)) (F.rows I.v) (o.eval I.v)=true}=filteredCount V args N y I:=by
    apply Nat.card_congr;apply Equiv.subtypeEquivRight;intro x
    exact (congrArg (·=true) (GlobalParityJoinedVerifier.original V args M P N y I.v I.level I.point I.mask I.pre (List.ofFn x)
      I.size_ I.length_ List.length_ofFn.symm)).to_iff
  rw [←card_];exact works _
#print axioms original
end Paper7.GlobalParityFilteredRequest
end
