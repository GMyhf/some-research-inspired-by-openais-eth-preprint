import Paper7.CircuitBlocksBoundaryAnalyze
import Paper7.QuadraticVerifierPhysicalGateState

namespace Paper7.CircuitBlocks.Boundary.Source
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def startOf (B : Term k):=(B.times (.constant 3)).plus (.constant 1)
def ownersAt (G B : Term k):=(afterGrid (startOf B) G (stepWidth B)).plus B
theorem position_values (G B : Term k) (v : Fin k→ℕ) (gs:G.eval v=g) (size:B.eval v=Code.width w g):
    (startOf B).eval v=header w g ∧ (ownersAt G B).eval v=bytes w g:=by
  have a:(startOf B).eval v=header w g:=by
    change (B.times (.constant 3)).eval v+1=3*Code.width w g+1;rw [Term.times_value,size];change Code.width w g*3+1=_;omega
  refine ⟨a,?_⟩;change (afterGrid (startOf B) G (stepWidth B)).eval v+B.eval v=_
  rw [after_value,a,gs,stepWidth_value,size];unfold header bytes;omega

def stage (N W G K B : Term k):Family k:=analyze N W G K B (startOf B) (ownersAt G B) N
def resultsAt (N W G K : Term k):=
  let U:=unitCount W G;let D:=afterGrid N U K;let F:=afterGrid D G U;afterGrid F U K

theorem original_bytes (N W G K B : Term k) (v : Fin k→ℕ)
    (O : Owners w g b) (p : Program (Gate (Fin w)) g) (o : Fin g) (m : ℤ→Bool)
    (wi:W.eval v=w) (gs:G.eval v=g) (bs:K.eval v=b) (bits:B.eval v=Code.width w g) (cap:b≤2^Code.width w g)
    (space:(sourceFile O p o).length≤N.eval v) (original:agree (sourceFile O p o).length m (memory (sourceFile O p o))):
    let D:=afterGrid N (unitCount W G) K;let F:=afterGrid D G (unitCount W G)
    let out:=rows 0 m ((stage N W G K B).rows v)
    Analysis O p out (N.eval v) (D.eval v) (F.eval v) ((resultsAt N W G K).eval v) ∧ agree (N.eval v) out m:=by
  obtain ⟨at_,dat⟩:=position_values G B v gs bits
  obtain ⟨src,_,labels,len⟩:=source_shape O p o cap
  have pos:0<Code.width w g:=Nat.succ_pos _;have sized:w+g≤(w+g)*Code.width w g:=Nat.le_mul_of_pos_right _ pos
  have heads:header w g+g*(6+2*Code.width w g)≤(sourceFile O p o).length:=by rw [len];unfold header bytes;omega
  have use:view m (header w g) (g*(6+2*Code.width w g))=Code.block (Code.width w g) (table p (fun _=>none)):=
    (view_stable _ _ _ _ _ original heads).trans src
  apply analyzed N W G K B (startOf B) (ownersAt G B) N v m O p wi gs bs
  · rw [bits];have:=Code.room w g;omega
  · rw [len] at space;omega
  · rw [at_,bits];exact heads.trans space
  · rw [dat,bits,←len];exact space
  · exact le_rfl
  · rwa [at_,bits]
  · intro i hi;rw [dat,bits]
    have h:=limit (bytes w g) (Code.width w g) (w+g) i hi
    have edge:bytes w g+i*Code.width w g+Code.width w g ≤(sourceFile O p o).length:=by rw [len];exact h
    exact (ExplicitStack.number_stable _ _ _ _ _ original edge).trans (labels i hi)

end Paper7.CircuitBlocks.Boundary.Source
#print axioms Paper7.CircuitBlocks.Boundary.Source.original_bytes

