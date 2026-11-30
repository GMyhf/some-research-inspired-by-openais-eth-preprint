import NativeBucketMeaning

namespace SharpETH.Compact.NativeDescriptorMonomials
open NativeBucket (listFrom)

def rowTerms {n : Nat} (S : Finset (Fin n)) :=
  (List.finRange n).filter (fun v => decide (v ∈ S))

def orderedRow {n : Nat} (i : Nat) (l : List (Nat × Fin n)) :=
  (l.filter (fun e => decide (e.1 = i))).map Prod.snd

theorem before_start {n : Nat} (cells : List (Finset (Fin n))) (start i : Nat)
    (hi : i < start) : orderedRow i (listFrom start cells) = [] := by
  induction cells generalizing start with
  | nil => rfl
  | cons a b ih =>
    have ne : start ≠ i := by omega
    simpa [orderedRow,listFrom,List.filter_map,Function.comp_def,ne,rowTerms]
      using ih (start+1) (by omega)

theorem orderedRow_append {n : Nat} (i : Nat) (a b : List (Nat × Fin n)) :
    orderedRow i (a++b)=orderedRow i a++orderedRow i b := by
  simp [orderedRow]

theorem indexed_row {n : Nat} (cells : List (Finset (Fin n))) (i : Fin cells.length)
    (start : Nat) : orderedRow (start+i.val) (listFrom start cells) = rowTerms (cells.get i) := by
  induction cells generalizing start with
  | nil => exact Fin.elim0 i
  | cons a b ih =>
    obtain ⟨k,hk⟩ := i
    cases k with
    | zero =>
      have hb := before_start b (start+1) start (by omega)
      change orderedRow start (((rowTerms a).map (fun v=>(start,v)))++listFrom (start+1) b)=rowTerms a
      rw [orderedRow_append,hb,List.append_nil]
      simp [orderedRow,List.filter_map,Function.comp_def,List.map_map]
    | succ k =>
      have hk' : k < b.length := by simpa using hk
      have hh := ih ⟨k,hk'⟩ (start+1)
      have eq : start+(k+1)=start+1+k := by omega
      have ne : start ≠ start+1+k := by omega
      change orderedRow (start+(k+1))
        (((rowTerms a).map (fun v=>(start,v)))++listFrom (start+1) b)=rowTerms (b.get ⟨k,hk'⟩)
      rw [eq,orderedRow_append,hh]
      simp [orderedRow,List.filter_map,Function.comp_def,ne]

theorem block_row (a : NativeBucket.Job) (i : Fin a.q.rows.length)
    (hi : i ∈ a.rowsBlock.set) :
    orderedRow i.val a.ordered = (List.finRange a.q.n).filter
      (fun v=>decide (v∈a.varsBlock.set ∧ v∈NativeIncidenceEnvelope.scope (a.q.rows.get i))) := by
  let j : Fin a.cells.length := ⟨i.val,by rw [NativeBucket.cells_length]; exact i.isLt⟩
  have h := indexed_row a.cells j 0
  rw [Nat.zero_add] at h
  change orderedRow i.val a.ordered = _ at h
  rw [h]
  unfold rowTerms
  congr 1
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change v∈a.cells[i.val]'j.isLt ↔ _
  rw [NativeBucket.cell_membership]
  simp [hi, NativeIncidenceEnvelope.scope_mem]

#print axioms before_start
#print axioms indexed_row
#print axioms block_row
end SharpETH.Compact.NativeDescriptorMonomials



