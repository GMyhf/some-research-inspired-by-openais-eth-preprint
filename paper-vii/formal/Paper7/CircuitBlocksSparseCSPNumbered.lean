import Paper7.CircuitBlocksSparseCSPSemantics
import Paper7.CircuitBlocksDeployedContraction

/-! Numeric vertex IDs and port packets in the actual D2 edge file represent
precisely the sparse-CSP tensors, including every isolated scalar. -/
noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP
open Boundary Boundary.Source Boundary.Deployment Boundary.BlockEntry
open Monomial Monomial.SourceGraph NativeDfsNetwork.BareGraph NativeDfsLeaf NativeNetwork NativeDfsNetwork.PortWords
attribute [local instance] Classical.propDecidable

def Shape.atBlock (x : Shape) (f : Predicates x) (b : Fin x.b) (bs : List Bool) : ℕ :=
  (x.table f b (fun q=> bits bs (portOrder x.owners x.program b q))).toNat

def Shape.amount (x : Shape) (f : Predicates x) (j : Fin (x.partition.L+x.partition.R)) (bs : List Bool) : ℕ :=
  if b : j.val<x.b then x.atBlock f ⟨j.val,b⟩ bs else (equality bs).toNat

def Shape.mag (x : Shape) (f : Predicates x) : Magnitude x.partition.data :=
  fun j bs => (BitStream.low 2 (x.amount f j bs) []).reverse

theorem table_range (x : Shape) (f : Predicates x) (b : Fin x.b) (Y : x.tree.incidence b→Bool) :
    0≤x.table f b Y ∧ x.table f b Y≤2 := by
  refine Fin.addCases (motive:=fun b=>∀Y:x.tree.incidence b→Bool,0≤x.table f b Y ∧ x.table f b Y≤2) ?_ ?_ b Y
  · intro j Z
    simp only [Shape.table,Fin.addCases_left]
    cases f j (x.ordered j Z) <;> decide
  · intro u _
    simp only [Shape.table,Fin.addCases_right]
    refine Fin.lastCases (motive:=fun u=>0≤x.scalar u ∧ x.scalar u≤2) ?_ ?_ u
    · simp [Shape.scalar]
    · intro i
      by_cases h:x.Used i <;> simp [Shape.scalar,h]

theorem amount_bound (x : Shape) (f : Predicates x) (j : Fin (x.partition.L+x.partition.R)) (bs : List Bool) :
    x.amount f j bs≤2 := by
  unfold Shape.amount
  split
  next h => have z:=table_range x f ⟨j.val,h⟩ (fun q=>bits bs (portOrder x.owners x.program _ q));unfold Shape.atBlock;omega
  next _ => cases equality bs <;> decide

theorem decoding (x : Shape) (f : Predicates x) (j : Fin (x.partition.L+x.partition.R)) (bs : List Bool) :
    entries x.partition.sign (x.mag f) j bs=(x.amount f j bs:ℤ) := by
  change (NativeJetBinaryPower.exponent ((BitStream.low 2 (x.amount f j bs) []).reverse):ℤ)=_
  rw [NativeJetBinaryPower.padded_value,Nat.mod_eq_of_lt ((amount_bound x f j bs).trans_lt (by decide))]

theorem row_block (x : Shape) (f : Predicates x) (j : Fin x.b) (X : Fin x.partition.M→Bool) :
    (x.amount f (Fin.castAdd x.partition.R (vertexId x.owners x.program (.inl j)))
      (packet (lhsMask x.owners x.program (.inl j)) X):ℤ) =
    (x.tree.network (x.table f)).lval (.inl j) (X∘edgeId x.owners x.program) := by
  rw [Shape.amount,dif_pos (show (Fin.castAdd x.partition.R (vertexId x.owners x.program (.inl j))).val<x.b from j.isLt),
    Shape.atBlock,block_packet,bits_ofFn,Int.toNat_of_nonneg (table_range ..).1]
  apply congrArg (x.table f j)
  funext q
  change X (edgeId x.owners x.program (.inl ((portOrder x.owners x.program j).symm (portOrder x.owners x.program j q)).val,false)) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem physical_weights (x : Shape) (f : Predicates x) :
    value x.partition.data (entries x.partition.sign (x.mag f))=weights (x.tree.network (x.table f))
      (edgeId x.owners x.program) (vertexId x.owners x.program) (wireId x.owners x.program) := by
  let p:=x.partition
  let net:=x.tree.network (x.table f)
  let name:=numbering net (vertexId x.owners x.program) (wireId x.owners x.program)
  funext i σ
  obtain ⟨z,rfl⟩:=name.surjective i
  rw [weights,show (numbering net (vertexId x.owners x.program) (wireId x.owners x.program)).symm (name z)=z from name.symm_apply_apply z]
  let field:=entries p.sign (x.mag f)
  cases z with
  | inl v =>
    change rowEntry p.data.x p.data.y _ _ σ (Fin.castAdd p.R (vertexId p.O p.P v))=_
    have h:=row_left p.data.x p.data.y (fun j=>field (Fin.castAdd p.R j)) (fun j=>field (Fin.natAdd p.L j)) (vertexId p.O p.P v) σ
    apply h.trans
    rw [left_word]
    change (entries x.partition.sign (x.mag f) _ _)=_
    rw [decoding]
    cases v with
    | inl j => exact row_block x f j σ
    | inr q =>
      have far : x.b≤(Fin.castAdd p.R (vertexId p.O p.P (.inr q))).val := id_copy p q
      rw [Shape.amount,dif_neg (Nat.not_lt.mpr far)]
      exact (copy_value p.O p.P q p.output σ).symm
  | inr u =>
    change rowEntry p.data.x p.data.y _ _ σ (Fin.natAdd p.L (wireId p.O p.P u))=_
    have h:=row_right p.data.x p.data.y (fun j=>field (Fin.castAdd p.R j)) (fun j=>field (Fin.natAdd p.L j)) (wireId p.O p.P u) σ
    apply h.trans
    rw [right_word]
    change (entries x.partition.sign (x.mag f) _ _)=_
    rw [decoding]
    have ge : x.b≤(Fin.natAdd p.L (wireId p.O p.P u)).val := by
      change x.b≤x.b+total p.O p.P+(wireId p.O p.P u).val; omega
    rw [Shape.amount,dif_neg (Nat.not_lt.mpr ge)]
    exact (subdivision_value p.O p.P u p.output σ).symm

theorem numbered_count (x : Shape) (f : Predicates x) :
    NativeNetwork.contraction (network x.partition.data (entries x.partition.sign (x.mag f)))=(x.count f:ℤ) := by
  rw [←integer_value,physical_weights,integer_graph]
  exact contraction x f

end Paper7.CircuitBlocks.SparseCSP
#print axioms Paper7.CircuitBlocks.SparseCSP.numbered_count
