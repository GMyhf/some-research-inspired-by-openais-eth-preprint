import Paper7.CircuitBlocksDeployedRows
import Paper7.CircuitBlocksD2GraphContraction
/-! The D2 contraction built on the emitted, numbered graph is exactly
the accepted-input count of the original gate file. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment
open Source SharedCircuit TruthCNF BlockEntry NativeDfsLeaf NativeDfsNetwork.PortWords
open Monomial Monomial.SourceGraph NativeNetwork
attribute [local irreducible] amount equality NativeIntegerMonomial.contraction NativeNetwork.contraction

theorem left_word (x:Partition) (v:(chain x.O x.P).Vertex) (σ:Fin x.M→Bool):
    selected false x.data.x x.data.y (vertexId x.O x.P v).val σ=packet (lhsMask x.O x.P v) σ:=
  left_ports x.data.x x.data.y (vertexId x.O x.P v) σ

theorem right_word (x:Partition) (v:(chain x.O x.P).Wire) (σ:Fin x.M→Bool):
    selected true x.data.x x.data.y (wireId x.O x.P v).val σ=packet (rhsMask x.O x.P v) σ:=
  right_ports x.data.x x.data.y (wireId x.O x.P v) σ

theorem row_left {e l r:ℕ} (x:Fin e→Fin l) (y:Fin e→Fin r) (L:Fin l→List Bool→ℤ) (R:Fin r→List Bool→ℤ)
    (j:Fin l) (σ:Fin e→Bool):rowEntry x y L R σ (Fin.castAdd r j)=L j (selected false x y j.val σ):=by
  rw [rowEntry,Fin.addCases_left]
theorem row_right {e l r:ℕ} (x:Fin e→Fin l) (y:Fin e→Fin r) (L:Fin l→List Bool→ℤ) (R:Fin r→List Bool→ℤ)
    (j:Fin r) (σ:Fin e→Bool):rowEntry x y L R σ (Fin.natAdd l j)=R j (selected true x y j.val σ):=by
  rw [rowEntry,Fin.addCases_right]

theorem weight_equal (x:Partition):
    value x.data (entries x.sign x.mag)=weights (graph x.O x.P x.output) (edgeId x.O x.P) (vertexId x.O x.P) (wireId x.O x.P):=by
  let net:=graph x.O x.P x.output
  let f:=numbering net (vertexId x.O x.P) (wireId x.O x.P)
  funext i σ;obtain ⟨z,rfl⟩:=f.surjective i
  rw [weights,show (numbering net (vertexId x.O x.P) (wireId x.O x.P)).symm (f z)=z from f.symm_apply_apply z]
  rcases z with v|v
  · change rowEntry x.data.x x.data.y _ _ σ (Fin.castAdd x.R (vertexId x.O x.P v))=_
    have h:=row_left x.data.x x.data.y (fun j=>entries x.sign x.mag (Fin.castAdd x.R j)) (fun j=>entries x.sign x.mag (Fin.natAdd x.L j)) (vertexId x.O x.P v) σ
    apply h.trans
    rw [left_word,decoded]
    rcases v with j|q
    · exact read_block x j σ
    · exact read_copy x q σ
  · change rowEntry x.data.x x.data.y _ _ σ (Fin.natAdd x.L (wireId x.O x.P v))=_
    have h:=row_right x.data.x x.data.y (fun j=>entries x.sign x.mag (Fin.castAdd x.R j)) (fun j=>entries x.sign x.mag (Fin.natAdd x.L j)) (wireId x.O x.P v) σ
    apply h.trans
    rw [right_word,decoded];exact read_wire x v σ

def Partition.count (x:Partition):=Nat.card {b:Fin x.w→Bool//x.P.run (Gate.value b) x.output=true}
theorem accepted (x:Partition):NativeNetwork.contraction (network x.data (entries x.sign x.mag))=(x.count:ℤ):=by
  rw [←integer_value,weight_equal];exact circuit_contraction x.O x.P x.output

theorem count_bound (x:Partition):x.count≤2^x.w:=by
  classical
  have h:=Fintype.card_le_of_injective (fun z:{b:Fin x.w→Bool//x.P.run (Gate.value b) x.output=true}=>z.val) Subtype.val_injective
  simpa only [Partition.count,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using h

end Paper7.CircuitBlocks.Boundary.Deployment
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.accepted
