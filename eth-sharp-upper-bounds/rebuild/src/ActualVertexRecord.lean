import ActualVertexWidth
import ActualClauseCode
import Paper7.NativePublicBinaryFiles

namespace SharpETH.Fixed.PreparedBank
noncomputable section
open Paper7 Paper7.NativeDfsControl.Files
open Paper7.CircuitEncoding.Code (field)
open Paper7.NativeDfsNetwork.Directory.Creation (originWidth)
open SharpETH.Fixed.Producer

structure VertexAddress where
  a : LegalClauseBank
  j : Fin (raggedVertices a)

def VertexAddress.source (x : VertexAddress) : Word :=
  pair x.a.source (tally x.j.val)

theorem actual_ragged_id :
    Computes VertexAddress.source (fun x=>field (raggedWidth x.a) x.j.val) := by
  have width := (copy VertexAddress.source).first.computes.then_ (ragged_width.reindex VertexAddress.a)
  have index : Prints VertexAddress.source (fun x=>tally x.j.val) := (copy VertexAddress.source).second
  let values : VertexAddress→Word := fun x=>pair (tally (raggedWidth x.a)) (tally x.j.val)
  apply (width.both index.computes).then_
  apply (NativePublicNumbers.binary_from values (fun x=>raggedWidth x.a) (fun x=>x.j.val) _
    (copy values).first (copy values).second).computes
  · intro x
    apply (Nat.lt_two_pow_self (n:=raggedWidth x.a)).trans'
    have h := x.j.isLt
    change x.j.val < originWidth (raggedVertices x.a) (x.a.geometry.data.records.length+x.a.n)
    unfold originWidth NativeDfsNetwork.Directory.charge
    omega


/-- Variant of the source rows with a bound of fixed dimension B.
The index's proof is an ordinary source specification, not machine advice. -/
structure SignedVertex where
  p : VertexAddress
  clause : p.j.val < p.a.rows.length

def SignedVertex.address (x : SignedVertex) : ExternalClause :=
  (x.p.a.address ⟨x.p.j.val,x.clause⟩).a

theorem actual_signed_vertex (B : Nat) :
    Computes (VertexAddress.source ∘ SignedVertex.p)
      (fun x=>pair (field (raggedWidth x.p.a) x.p.j.val) (clauseSignature B x.address).code) := by
  apply actual_clause_record B _ _ SignedVertex.address (actual_ragged_id.reindex SignedVertex.p)
  exact (copy _).computes

theorem actual_nonsigned_code (B : Nat) (tag : Fin 4) {I : Type}
    (src id : I→Word) (d : I→Nat) (ip : Computes src id)
    (dp : Computes src (fun i=>tally (d i))) :
    Computes src (fun i=>pair (id i) (other B (d i) tag).code) :=
  ip.both (dp.both ((constant src (tally tag.val)).computes.both
    (constant src (List.replicate (2*B) false)).computes))

structure ChainVertex where
  p : VertexAddress
  pastClauses : p.a.rows.length ≤ p.j.val
  chain : p.j.val < p.a.allRows.length

def ChainVertex.rowAddr (x : ChainVertex) :
    Σ a : LegalClauseBank, Fin a.allRows.length := ⟨x.p.a,⟨x.p.j.val,x.chain⟩⟩

theorem actual_chain_vertex (B : Nat) :
    Computes (VertexAddress.source ∘ ChainVertex.p)
      (fun x=>pair (field (raggedWidth x.p.a) x.p.j.val)
        (other B (x.p.a.allRows.get (x.rowAddr).2).length 1).code) := by
  exact actual_nonsigned_code B 1 _ _ _ (actual_ragged_id.reindex ChainVertex.p)
    (actual_left_degree.reindex ChainVertex.rowAddr)

theorem actual_constant_degree_vertex (B : Nat) (d : Nat) (tag : Fin 4) :
    Computes VertexAddress.source
      (fun x=>pair (field (raggedWidth x.a) x.j.val) (other B d tag).code) :=
  actual_nonsigned_code B tag _ _ _ actual_ragged_id
    (constant VertexAddress.source (tally d)).computes
#print axioms actual_ragged_id
#print axioms actual_signed_vertex
#print axioms actual_nonsigned_code
#print axioms actual_chain_vertex
#print axioms actual_constant_degree_vertex
end
end SharpETH.Fixed.PreparedBank


