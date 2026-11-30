import Paper7.GlobalParityHostTruthIdentity
import Paper7.GlobalParityCountedDeclarations

/-! The ordinary unweighted adjacency tape determines the complete raw
host-verifier file. The clock width and the number of gates and clauses
are all measured by their own traversals; the original file provides no
preloaded counters or Boolean auxiliary assignment. -/
namespace Paper7.GlobalParityRawVerifierBinary
open WordSimulation WordSimulation.Bitonic.PublicTrace
open MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open PackedLog.Reply.PublicFile ReductionLanguages CircuitLanguages CircuitLanguages.Preparation
open DNNF.Explicit.PinnedFile GlobalParityGateBlocks GlobalParityHostTruthIdentity GlobalParitySquareSource
open GlobalParityHostTruthFile DefinitionalCNF
def numeric (d k:ℕ):=rename (id_ d k) (F d k)
def inner (D K z o:Term t):ReadPlan t:=GlobalParityCountedDeclarations.plan
  (numInputs D K) z o (GlobalParityHostVerifier.program D K) (shape D K)
theorem inner_ (D K z o:Term t) (v:Fin t→ℕ) (m:ℤ→Bool) (dim:D.eval v=d+1) (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (inner D K z o).bits v m=PermissionIndexedFile.write (numeric d (K.eval v)):=by
  apply GlobalParityCountedDeclarations.physical (numInputs D K) z o (GlobalParityHostVerifier.program D K) (shape D K) v m _ _ _ lo hi
  · rw [num_ D K v dim,GlobalParityHostVerifier.original D K v dim,List.length_map,GlobalParityTruthRecords.size];rfl
  · rw [GlobalParityHostTruthIdentity.original (fun j:ℕ=>m j) D K v dim]
    change rename _ _=rename Fin.val (rename _ _);rw [composed];rfl
def plan:ReadPlan 2:=GlobalParityDimensionPlan.measure index
  (inner index.up index (lengthTerm.up.up.plus (.constant 1)) lengthTerm.up.up)
theorem physical:∃M:Decider,∃o:Fin M.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin M o f (fun n=>C*(n+1)^e) ∧
    ∀d:ℕ,∀x:Fin ((d+1)*(d+1))→Bool,f (GlobalParitySquareSource.input (d+1) x)=Fields.word (PermissionIndexedFile.write (numeric d (Nat.clog 2 (d+1)))):=by
  let s:=GlobalParitySquareSource.source plan
  obtain ⟨C,e,run_⟩:=Raw.files s
  refine ⟨Raw.machine s,Raw.port s,fun x=>Fields.word (Raw.original s x),C,e,run_,?_⟩
  intro d x;apply congrArg Fields.word
  rw [bits_,plan,GlobalParityDimensionPlan.measured _ _ _ _ (show 0 < index.eval (env (d+1)) from Nat.zero_lt_succ d)]
  let v:=env (d+1);let q:=Nat.clog 2 (d+1);let u:=extend v q
  change (inner _ _ _ _).bits u _=_
  apply inner_ _ _ _ _ u _ (by rw [Term.lifted];exact index_value ..)
  · change ram (d+1) x (lengthTerm.up.up.eval u+1:ℕ)=false
    rw [Term.lifted];exact (cells _ x).2.1
  · rw [Term.lifted];exact (cells _ x).1
#print axioms physical
end Paper7.GlobalParityRawVerifierBinary

