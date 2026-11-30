import SharpFlowerOptimalNormalize

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7.MainSparse

variable {n : ℕ}

local notation "RClause" => transportClause (actualLitEquiv n)

theorem row_hit_iff (x : RawScan) (C : Finset (Fin x.n)) :
    (x.row C).hit ↔ x.H ⊆ C ∧ C.card=x.target := Iff.rfl

theorem clause_sdiff (A B : Finset (Fin (2*n))) :
    RClause (A \ B) = RClause A \ RClause B := by
  ext z
  obtain ⟨q,rfl⟩ := (actualLitEquiv n).surjective z
  simp [transportClause]

theorem raw_left_relabel (q : UnitsRequest) (rows : List (Finset (Fin (2*q.vars))))
    (positive : 0<rows.length) (c : ℕ) :
    let x : RawScan := ⟨2*q.vars,q.H,c,rows,positive,q.units⟩
    relabelRows (x.acc false x.rows.length)
      = insert (transportClause (actualLitEquiv q.vars) q.H)
          (remaining (relabelRows rows) c (transportClause (actualLitEquiv q.vars) q.H)) := by
  intro x
  ext D
  let C := D.map (actualLitEquiv q.vars).symm.toEmbedding
  have link : transportClause (actualLitEquiv q.vars) C=D := clause_roundtrip D
  rw [←link]
  change transportClause (actualLitEquiv q.vars) C∈relabelRows (x.acc false x.rows.length) ↔ _
  rw [relabel_mem,x.left_raw_membership,Finset.mem_insert,remaining,Finset.mem_sdiff,
      selected,Finset.mem_filter,relabel_mem]
  have eq := (transport_inj (actualLitEquiv q.vars)).eq_iff (a:=C) (b:=q.H)
  have wide : (transportClause (actualLitEquiv q.vars) C).card=C.card := Finset.card_map _
  have sub := transport_subset (actualLitEquiv q.vars) q.H C
  change C=q.H ∨ C∈rows ∧ ¬(x.row C).hit ↔ _
  rw [eq,wide,sub,row_hit_iff]
  tauto
set_option maxHeartbeats 1200000 in
theorem raw_right_relabel (q : UnitsRequest) (rows : List (Finset (Fin (2*q.vars))))
    (positive : 0<rows.length) (c : ℕ) :
    let x : RawScan := ⟨2*q.vars,q.H,c,rows,positive,q.units⟩
    let H := transportClause (actualLitEquiv q.vars) q.H
    relabelRows (x.acc true x.rows.length)
      = remaining (relabelRows rows) c H ∪ petals (relabelRows rows) c H ∪ units H := by
  intro x H
  let tr := transportClause (actualLitEquiv q.vars)
  ext D
  let C := D.map (actualLitEquiv q.vars).symm.toEmbedding
  have link : transportClause (actualLitEquiv q.vars) C=D := clause_roundtrip D
  rw [←link]
  rw [relabel_mem,x.right_raw_membership,Finset.mem_union,Finset.mem_union]
  have selected_ (A : Finset (Fin (2*q.vars))) :
      tr A ∈ selected (relabelRows rows) c H ↔ A∈rows ∧ (x.row A).hit := by
    have wide : (tr A).card=A.card := Finset.card_map _
    change tr A ∈ selected (relabelRows rows) c (tr q.H) ↔ _
    rw [selected,Finset.mem_filter,relabel_mem,wide,transport_subset,row_hit_iff]
    tauto
  have rem : tr C∈remaining (relabelRows rows) c H ↔ C∈rows ∧ ¬(x.row C).hit := by
    rw [remaining,Finset.mem_sdiff,relabel_mem,selected_]
    tauto
  have pet : tr C∈petals (relabelRows rows) c H ↔
      ∃ A∈rows, (x.row A).hit ∧ C=A \ q.H := by
    rw [petals,Finset.mem_image]
    constructor
    · rintro ⟨A,hA,eq⟩
      let B := A.map (actualLitEquiv q.vars).symm.toEmbedding
      have linkB : tr B=A := clause_roundtrip A
      rw [←linkB] at hA eq
      obtain ⟨hit,match_⟩ := (selected_ B).mp hA
      change tr B \ tr q.H = tr C at eq
      rw [←clause_sdiff] at eq
      exact ⟨B,hit,match_,((transport_inj (actualLitEquiv q.vars)) eq).symm⟩
    · rintro ⟨A,hA,hit,e⟩
      refine ⟨tr A,(selected_ A).mpr ⟨hA,hit⟩,?_⟩
      rw [e]
      exact (clause_sdiff _ _).symm
  have unit_ : tr C∈units H ↔ C∈q.units := by
    rw [show units H=relabelRows q.units from (actual_units q).symm,relabel_mem]
  rw [rem,pet,unit_]
  change (C∈rows ∧ ¬(x.row C).hit) ∨ ((∃ A∈rows, (x.row A).hit ∧ C=A \ q.H) ∨ C∈q.units) ↔ _
  exact or_assoc.symm

#print axioms raw_right_relabel
#print axioms raw_left_relabel
end ETHSharpOuter.SparseDfs.Flower






