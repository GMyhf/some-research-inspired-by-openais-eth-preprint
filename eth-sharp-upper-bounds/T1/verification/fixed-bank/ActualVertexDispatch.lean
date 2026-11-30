import ActualVertexRecord
import Paper7.NativeDfsPolynomialChoice

namespace SharpETH.Fixed.PreparedBank
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
open Paper7 Paper7.NativeDfsControl.Files
open Paper7.CircuitEncoding.Code (field)
open SharpETH.Fixed.Producer

theorem branch_computes {I : Type} (s w : I→Word) (f : I→Bool)
    (flag : Computes s (fun i=>[f i]))
    (yes : Computes (s ∘ Subtype.val (p:=fun i=>f i=true))
      (w ∘ Subtype.val (p:=fun i=>f i=true)))
    (no : Computes (s ∘ Subtype.val (p:=fun i=>f i=false))
      (w ∘ Subtype.val (p:=fun i=>f i=false))) :
    Computes s w := by
  let pair_ : I→Word := fun i=>pair [f i] (s i)
  apply (flag.both (copy s).computes).then_
  apply Computes.partition pair_ w f (copy pair_).first
    (Subtype.val (p:=fun i=>f i=false)) (Subtype.val (p:=fun i=>f i=true))
  · exact ((copy pair_).second.reindex (Subtype.val (p:=fun i=>f i=false))).computes.then_ no
  · exact ((copy pair_).second.reindex (Subtype.val (p:=fun i=>f i=true))).computes.then_ yes
  · intro i
    cases h : f i
    · exact Or.inl ⟨⟨i,h⟩,rfl,rfl⟩
    · exact Or.inr ⟨⟨i,h⟩,rfl,rfl⟩

theorem before {I : Type} {s : I→Word} {a b : I→Nat}
    (x : Computes s (fun i=>tally (a i))) (y : Computes s (fun i=>tally (b i))) :
    Computes s (fun i=>[decide (a i < b i)]) :=
  (x.both y).then_ (((lessThan (fun i=>tally (a i)) (fun i=>tally (b i))).computes).congr
    (fun i=>by simp [tally]))

def vertexId (x : VertexAddress) : Word := field (raggedWidth x.a) x.j.val
def leftBound (x : VertexAddress) : Nat := x.a.allRows.length+x.a.n
def rightOldBound (x : VertexAddress) : Nat := leftBound x+x.a.geometry.R

theorem before_clause :
    Computes VertexAddress.source (fun x=>[decide (x.j.val<x.a.rows.length)]) := by
  let p := copy VertexAddress.source
  let left := fun x : VertexAddress => pair (SharpUpper.Canonical.cpTuple x.a.n x.a.rows.length x.a.k)
      (pair (serial (x.a.rows.map SharpUpper.Canonical.row)) (List.replicate x.a.n false))
  have c : Prints VertexAddress.source left :=
    p.first.congr (fun x=>cpInput_row_record_bank x.a.n x.a.k x.a.rows)
  have t := c.first.congr (fun x=>show SharpUpper.Canonical.cpTuple x.a.n x.a.rows.length x.a.k =
    pair (tally x.a.n) (pair (tally x.a.rows.length) (pair (tally x.a.k) [])) from rfl)
  exact before p.second.computes t.second.first.computes

theorem before_chain :
    Computes VertexAddress.source (fun x=>[decide (x.j.val<x.a.allRows.length)]) :=
  before (copy VertexAddress.source).second.computes
    ((copy VertexAddress.source).first.computes.then_ (ragged_L.reindex VertexAddress.a))

theorem before_left_neutral :
    Computes VertexAddress.source (fun x=>[decide (x.j.val<leftBound x)]) :=
  before (copy VertexAddress.source).second.computes
    ((copy VertexAddress.source).first.computes.then_ ((addTally ragged_L ragged_N).reindex VertexAddress.a))

theorem before_right_old :
    Computes VertexAddress.source (fun x=>[decide (x.j.val<rightOldBound x)]) :=
  before (copy VertexAddress.source).second.computes
    ((copy VertexAddress.source).first.computes.then_ ((addTally (addTally ragged_L ragged_N)
      ragged_R).reindex VertexAddress.a))

def rowSignature (B : Nat) (x : VertexAddress) : Signature :=
  if c : x.j.val < x.a.rows.length then clauseSignature B (x.a.address ⟨x.j.val,c⟩).a
  else if h : x.j.val < x.a.allRows.length then
    other B (x.a.allRows.get ⟨x.j.val,h⟩).length 1
  else if x.j.val < leftBound x then other B 1 2
  else if x.j.val < rightOldBound x then other B 2 1
  else other B 1 3

def rowRecord (B : Nat) (x : VertexAddress) : Word :=
  pair (vertexId x) (rowSignature B x).code

private theorem constant_region {I : Type} (B d : Nat) (tag : Fin 4) (p : I→VertexAddress)
    (valid : ∀ i,rowSignature B (p i) = other B d tag) :
    Computes (VertexAddress.source ∘ p) (rowRecord B ∘ p) := by
  apply ((actual_constant_degree_vertex B d tag).reindex p).congr
  intro i
  change _=pair (vertexId (p i)) (rowSignature B (p i)).code
  rw [valid i]
  rfl

private theorem right_region (B : Nat) {I : Type} (p : I→VertexAddress)
    (cl : ∀ i, ¬(p i).j.val<(p i).a.rows.length)
    (ch : ∀ i, ¬(p i).j.val<(p i).a.allRows.length)
    (lf : ∀ i, ¬(p i).j.val<leftBound (p i)) :
    Computes (VertexAddress.source ∘ p) (rowRecord B ∘ p) := by
  let mark : I→Bool := fun i=>decide ((p i).j.val<rightOldBound (p i))
  apply branch_computes (VertexAddress.source ∘ p) (rowRecord B ∘ p) mark (before_right_old.reindex p)
  · refine constant_region B 2 1 (fun i : {x : I // mark x=true}=>p i.val) ?_
    intro i
    have h : (p i.val).j.val<rightOldBound (p i.val) := of_decide_eq_true i.property
    simp [rowSignature,cl,ch,lf,h]
  · refine constant_region B 1 3 (fun i : {x : I // mark x=false}=>p i.val) ?_
    intro i
    have hh : ¬(p i.val).j.val<rightOldBound (p i.val) := of_decide_eq_false i.property
    simp [rowSignature,cl,ch,lf,hh]

private theorem after_chain (B : Nat) {I : Type} (p : I→VertexAddress)
    (cl : ∀ i, ¬(p i).j.val<(p i).a.rows.length)
    (ch : ∀ i, ¬(p i).j.val<(p i).a.allRows.length) :
    Computes (VertexAddress.source ∘ p) (rowRecord B ∘ p) := by
  let mark : I→Bool := fun i=>decide ((p i).j.val<leftBound (p i))
  apply branch_computes (VertexAddress.source ∘ p) (rowRecord B ∘ p) mark (before_left_neutral.reindex p)
  · refine constant_region B 1 2 (fun i : {x : I // mark x=true}=>p i.val) ?_
    intro i
    have h : (p i.val).j.val<leftBound (p i.val) := of_decide_eq_true i.property
    simp [rowSignature,cl,ch,h]
  · exact right_region B (fun i : {x : I // mark x=false}=>p i.val) (fun i=>cl i.val)
      (fun i=>ch i.val) (fun i=>of_decide_eq_false i.property)

theorem actual_all_types (B : Nat) : Computes VertexAddress.source (rowRecord B) := by
  apply branch_computes VertexAddress.source (rowRecord B) (fun x=>decide (x.j.val<x.a.rows.length)) before_clause
  · let r (x : {x : VertexAddress // decide (x.j.val<x.a.rows.length)=true}) : SignedVertex :=
      ⟨x.val,of_decide_eq_true x.property⟩
    apply ((actual_signed_vertex B).reindex r).congr
    intro x
    simp [rowRecord,rowSignature,r,SignedVertex.address,vertexId,of_decide_eq_true x.property,
      Function.comp_def]
  · let A := {x : VertexAddress // decide (x.j.val<x.a.rows.length)=false}
    let emb : A→VertexAddress := Subtype.val
    let mark : A→Bool := fun x=>decide ((emb x).j.val<(emb x).a.allRows.length)
    apply branch_computes (VertexAddress.source ∘ emb) (rowRecord B ∘ emb) mark
      (before_chain.reindex emb)
    · let r (x : {x : A // mark x=true}) : ChainVertex :=
        ⟨x.val.val, Nat.le_of_not_gt (of_decide_eq_false x.val.property),
          of_decide_eq_true x.property⟩
      apply ((actual_chain_vertex B).reindex r).congr
      intro x
      have hn := of_decide_eq_false x.val.property
      have hc := of_decide_eq_true x.property
      simp [rowRecord,rowSignature,r,ChainVertex.rowAddr,vertexId,hn,hc,emb,mark,Function.comp_def]
    · exact after_chain B (fun x : {x : A // mark x=false}=>emb x.val)
        (fun x=>of_decide_eq_false x.val.property)
        (fun x=>of_decide_eq_false x.property)


#print axioms branch_computes
#print axioms actual_all_types
def rawMetadataFile (B : Nat) (a : LegalClauseBank) : Word :=
  pair (tally a.n) (serial ((List.finRange (raggedVertices a)).map
    (fun j=>rowRecord B ⟨a,j⟩)))

theorem raw_metadata (B : Nat) :
    Computes LegalClauseBank.source (rawMetadataFile B) := by
  let ctx := LegalClauseBank.source
  let chunk (a : LegalClauseBank) (j : Nat) : Word :=
    if h : j<raggedVertices a then pair (rowRecord B ⟨a,⟨j,h⟩⟩) [] else []
  let A := Σ a : LegalClauseBank, Fin (raggedVertices a)
  let emb (z : A) : VertexAddress := ⟨z.1,z.2⟩
  have cb : Computes (fun z : A=>pair (ctx z.1) (tally z.2.val))
      (fun z=>chunk z.1 z.2.val) := by
    apply (((actual_all_types B).reindex emb).both (constant _ []).computes).congr
    intro z
    simp [chunk,z.2.isLt,emb,Function.comp_def]
  have npos (a : LegalClauseBank) : 0<raggedVertices a := by
    have h := a.npos
    unfold raggedVertices
    omega
  have loop := collect_rows ctx raggedVertices chunk npos cb
  have bank := ((copy ctx).computes.both ragged_vertex_count).then_ loop
  have eq (a : LegalClauseBank) :
      NativeDfsBatch.collected (chunk a) (raggedVertices a) =
        serial ((List.finRange (raggedVertices a)).map (fun j=>rowRecord B ⟨a,j⟩)) := by
    unfold NativeDfsBatch.collected
    rw [←List.map_coe_finRange,List.flatMap_map]
    generalize List.finRange (raggedVertices a)=l
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.flatMap_cons,List.map_cons,Function.comp_apply,ih]
      change chunk a j.val ++ _ = _
      rw [show chunk a j.val = pair (rowRecord B ⟨a,j⟩) [] from dif_pos j.isLt]
      rfl
  exact (ragged_N.both bank).congr (fun a=>congrArg (pair (tally a.n)) (eq a))

#print axioms raw_metadata

/-- Auditable remaining boundary: one must identify the raw metadata bytes
with the independently typed native shape, not assume a truth oracle. -/
theorem raw_descriptor_if_exact (B : Nat) (x : LegalClauseBank→NativePrepared B)
    (same : ∀ a,rawMetadataFile B a=sourceFile (x a).shape (x a).signatures (x a).n) :
    Computes LegalClauseBank.source (fun a=>SharpETH.Fixed.NativeCallbackBank.descriptor (x a).shape (x a).n) :=
  ((raw_metadata B).congr same).then_ ((actual_native_descriptor_file B).reindex x)

#print axioms raw_descriptor_if_exact

end
end SharpETH.Fixed.PreparedBank





