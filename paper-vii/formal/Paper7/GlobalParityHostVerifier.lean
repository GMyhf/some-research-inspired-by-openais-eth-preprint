import Paper7.GlobalParityHostMatching
import Paper7.GlobalParityHostArcs
import Paper7.GlobalParityRootSchedule

/-! The complete row printer, on just two public integer counters,
emits the original compactly named directed Hamiltonian shared files.
Every conjunction, predecessor, root bit and guarded arc is included. -/
namespace Paper7.GlobalParityHostVerifier
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks
open GlobalParityGateBlocks GlobalParityMatchingRecords GlobalParityTruthRecords
open GlobalParityPhysicalJoin GlobalParityPublicArcNames PermanentEncoding HCSwitch
open GraphEdgeLists
def edges (D:Term k):=D.times (D.minus (.constant 1))
def program (D K:Term k):Code k:=merge (merge (GlobalParityHostMatching.program D) (GlobalParityRootSchedule.root (edges D) K))
  (GlobalParityHostArcs.program D K)
def source (d k:ℕ):=HamiltonianVerifier.Input (Edge (loopless (d+1))) (d+1) k
def typed (d k:ℕ):List (Row (source d k)):=GlobalParityVerifierFile.rows_ (src (loopless _)) (dst (loopless _))
  (out (loopless _)) (incoming (loopless _)) 0 (all (loopless _))
theorem checked (D K:Term k) (v:Fin k→ℕ) (dimension:D.eval v=d+1):
    (program D K).denote val_ v=(typed d (K.eval v)).map (mapped (fun x=>(input d (K.eval v) x).val)):=by
  let w:=K.eval v;let name_:source d w→ℕ:=fun x=>(input d w x).val
  let L:=conjunction (List.ofFn (single (out (loopless (d+1))) (incoming (loopless _))))
  have m:(GlobalParityHostMatching.program D).denote val_ v=((L.map (mapped Sum.inl)).map (mapped name_)):=by
    rw [map_comp];exact GlobalParityHostMatching.source_ D v dimension
  have root_: (GlobalParityRootSchedule.root (edges D) K).denote val_ v=
      (GlobalParityRootRecords.records (List.ofFn (fun j:Fin w=>(Sum.inr (0,j):source d w)))).map (mapped name_):=by
    rw [GlobalParityRootSchedule.original,map_root,List.map_ofFn]
    have E:(edges D).eval v=(d+1)*d:=by rw [edges,Term.times_value];change D.eval v*(D.eval v-1)=_;rw [dimension];rfl
    rw [E];apply congrArg GlobalParityRootRecords.records;apply congrArg List.ofFn;funext j
    change (d+1)*d+j.val=(input d w (.inr (0,j))).val
    rw [bit_id];simp
  have a:=GlobalParityHostArcs.source_ D K v dimension
  change _=(join (join _ _) _).map (mapped name_)
  rw [program,merged,merged,m,root_,a,map_join,map_join];rfl
theorem original (D K:Term k) (v:Fin k→ℕ) (dimension:D.eval v=d+1):
    (program D K).denote val_ v=
      (file (LinearHamiltonian.compile (k:=K.eval v) (src (loopless (d+1))) (dst (loopless _)) (out (loopless _))
        (incoming (loopless _)) 0 (all (loopless _))).body).map (mapped (fun x=>(input d (K.eval v) x).val)):=by
  rw [GlobalParityVerifierFile.source];exact checked D K v dimension
#print axioms original
end Paper7.GlobalParityHostVerifier

