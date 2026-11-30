import SharpFixedConcreteNativeJob

namespace SharpETH.Fixed.ConcreteNative
open Concrete Incidence
open scoped Classical
noncomputable section
variable {n : ℕ} {F : Formula (Fin n)}

def clauseVal (C : F) (a : Wire F→Bool) (v : Fin n) : Bool :=
  if h : v∈scope C.val then a (.inl ⟨C,⟨v,h⟩⟩) else false

theorem clause_ports_bits (C : F) (a : Wire F→Bool) :
    (clauseWires C).map a = ordinalBits C.val (clauseVal C a) := by
  unfold clauseWires ordinalBits
  rw [List.map_map]
  conv_rhs => rw [← List.attach_map_val]
  apply List.map_congr_left
  intro v _
  have ok := (mem_variableOrder ..).mp v.property
  simp [clauseVal,ok]

theorem clause_value_literal (C : F) (a : Wire F→Bool) (l : Fin n × Bool) (h : l∈C.val) :
    clauseVal C a l.1=a (literalPort (C:=C) l h) := by
  have hm : l.1 ∈ scope C.val := Finset.mem_image.mpr ⟨l,h,rfl⟩
  simp [clauseVal,hm,literalPort]

theorem local_clause_sem (C : F) (a : Wire F→Bool) :
    rowEval (.signed (ordinalLiterals C.val C.val.toList)) ((clauseWires C).map a)=true ↔
      ∃ (l : Fin n × Bool) (h : l∈C.val), a (literalPort (C:=C) l h)=l.2 := by
  rw [clause_ports_bits,ordinal_eval_eq _ _ (fun _=>Finset.mem_toList)]
  exact ⟨fun ⟨l,h,ok⟩=>⟨l,h,(clause_value_literal C a l h).symm.trans ok⟩,
    fun ⟨l,h,ok⟩=>⟨l,h,(clause_value_literal C a l h).trans ok⟩⟩

theorem local_chain_sem (r : List (Wire F)) (a : Wire F→Bool) :
    rowEval .equal (r.map a)=true ↔ ∃ b, constantOn a r b := by
  rw [equal_row_iff]
  simp only [constantOn,List.mem_map]
  exact ⟨fun ⟨b,h⟩=>⟨b,fun e he=>h _ ⟨e,he,rfl⟩⟩,
    fun ⟨b,h⟩=>⟨b,fun _ ⟨e,he,hit⟩=>hit ▸ h e he⟩⟩

def every_left (cs : List F) (a : Wire F→Bool) : Prop :=
  ∀ j : Fin (emittedRows cs).length,
    rowEval (emittedKind cs j) (((emittedRows cs).get j).map a)=true

theorem every_left_iff_graph (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs)
    (a : Wire F→Bool) : every_left cs a ↔ graphOK F a := by
  let chains := (List.finRange n).flatMap (concreteChain cs)
  have Hlen : (emittedRows cs).length = cs.length + chains.length := by
    simp [emittedRows,chains]
  have left (j : Fin (emittedRows cs).length) (h : j.val<cs.length) :
      (emittedRows cs).get j = clauseWires (cs.get ⟨j.val,h⟩) := by
    unfold emittedRows
    have h' : j.val < (cs.map clauseWires).length := by simpa
    simp only [List.get_eq_getElem,List.getElem_append_left h',List.getElem_map]
  have right (j : Fin (emittedRows cs).length) (h : cs.length ≤ j.val) :
      (emittedRows cs).get j ∈ chains := by
    unfold emittedRows
    have h' : (cs.map clauseWires).length ≤ j.val := by simpa
    rw [List.get_eq_getElem,List.getElem_append_right h']
    exact List.getElem_mem _
  constructor
  · intro all
    constructor
    · intro v
      apply (scan_chain_equiv hd hc v a).mp
      intro row hm
      have hin : row∈chains :=
        List.mem_flatMap.mpr ⟨v,List.mem_finRange _,hm⟩
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hin
      let x : Fin (emittedRows cs).length := ⟨cs.length+j,by omega⟩
      have off : cs.length ≤ x.val := by dsimp [x]; omega
      have atx : (emittedRows cs).get x = row := by
        unfold emittedRows
        have h' : (cs.map clauseWires).length ≤ x.val := by simpa using off
        rw [List.get_eq_getElem,List.getElem_append_right h']
        simp only [List.length_map]
        change chains[cs.length+j-cs.length]=row
        simpa only [Nat.add_sub_cancel_left] using he
      simpa only [emitted_chain_kind cs x off,atx,local_chain_sem] using all x
    · intro C
      obtain ⟨j,hj,hit⟩ := List.mem_iff_getElem.mp (hc C)
      let x : Fin (emittedRows cs).length := ⟨j,by omega⟩
      have atx := all x
      rw [left x hj,emittedKind,dif_pos hj] at atx
      have he : cs.get ⟨x.val,hj⟩=C := hit
      rw [he,local_clause_sem] at atx
      exact atx
  · rintro ⟨eq,clauses⟩ j
    by_cases h : j.val<cs.length
    · rw [left j h,emittedKind,dif_pos h,local_clause_sem]
      exact clauses _
    · rw [emitted_chain_kind cs j (Nat.le_of_not_gt h),local_chain_sem]
      obtain ⟨v,_,hm⟩ := List.mem_flatMap.mp (right j (Nat.le_of_not_gt h))
      exact (scan_chain_equiv hd hc v a).mpr (eq v) _ hm

#print axioms clause_ports_bits
#print axioms local_clause_sem
#print axioms local_chain_sem
#print axioms every_left_iff_graph
end
end SharpETH.Fixed.ConcreteNative


