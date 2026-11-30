import RawRaggedGeometry
import TypedRowBinding
import SharpFixedConcreteNative

namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
open SharpETH.Fixed.Concrete SharpETH.Fixed.ConcreteNative SharpETH.Fixed.NativeIncidence
open SharpETH.Fixed.Incidence NativeDfsActive
open CircuitEncoding.Code
local instance : BEq Word := instBEqOfDecidableEq

theorem coded_owner_map {W : Type} (rs : List (List W)) (f : W → Word) :
    row_occurrences (rs.map (List.map f)) = (ownedRows rs).map (fun p=>(p.1.val,f p.2)) := by
  have len : (rs.map (List.map f)).length=rs.length := List.length_map _
  let n := (rs.map (List.map f)).length
  have all : (List.finRange n).map (Fin.cast len) = List.finRange rs.length := by
    apply List.ext_getElem
    · simp [n]
    · intro i ha hb
      simp only [List.getElem_map,List.getElem_finRange]
      apply Fin.ext
      have hz : i < (List.finRange n).length := by simpa only [List.length_map] using ha
      rw [List.getElem_finRange hz]
      rfl
  unfold row_occurrences ownedRows
  conv_rhs => rw [←all,List.flatMap_map]
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  simp [List.get_eq_getElem,List.map_map,Function.comp_def]

theorem actual_packed_records_exact (p : LegalClauseBank) {F : Formula (Fin p.n)}
    (cs : List F) (size : p.rows.length=cs.length) (hd : cs.Nodup) (hc : ∀ C, C∈cs)
    (rel : ScopeMatch p cs size) :
    p.packedRecords.records =
      (ownedRows (emittedRows cs)).map (fun q=>(q.1.val,fixedWireCode cs q.2)) := by
  change row_occurrences p.allRows=_
  rw [all_coded_rows_exact p cs size hd hc rel,coded_owner_map]

theorem packed_visible_pairs {L R : Nat} (seen : List (Fin R)) (xs : List (Occurrence L R)) :
    (packed seen xs).map (fun q=>(q.1,q.2.1))=xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons a l ih =>
    cases a
    simp [packed,ih]

private theorem get_equal {W : Type} {a b : List W} (eq : a=b) (j : Nat)
    (ha : j<a.length) (hb : j<b.length) :
    a[j]'ha=b[j]'hb := by
  cases eq
  rfl

private theorem flatten_map_projection {W : Type} (rs : List (List W)) (code : W → Word) :
    ((ownedRows rs).map (fun p=>(p.1.val,code p.2))).map Prod.snd =
      ((ownedRows rs).map Prod.snd).map code := by
  simp only [List.map_map,Function.comp_def]

theorem typed_geometry_dimensions (p : LegalClauseBank) {F : Formula (Fin p.n)}
    (cs : List F) (size : p.rows.length=cs.length) (hd : cs.Nodup) (hc : ∀ C, C∈cs)
    (rel : ScopeMatch p cs size) :
    p.geometry.L=(emittedRows cs).length ∧ p.geometry.R=(inventory cs).length ∧
    p.geometry.data.records.length=(packed [] (input cs hd hc p.npos).live).length := by
  have h := actual_packed_records_exact p cs size hd hc rel
  have l : p.geometry.L=(emittedRows cs).length := by
    change p.allRows.length=_
    rw [all_coded_rows_exact p cs size hd hc rel,List.length_map]
  have r : p.geometry.R=(inventory cs).length := by
    change (p.packedRecords.records.map Prod.snd).dedup.length=_
    rw [h,flatten_map_projection,owned_projection,coded_inventory_exact cs hc,List.length_map]
  have e : p.geometry.data.records.length=(packed [] (input cs hd hc p.npos).live).length := by
    change p.packedRecords.records.length=(packed [] (actualRows cs hd hc)).length
    rw [h,List.length_map,bank_length,actualRows,numberRows,List.length_map]
  exact ⟨l,r,e⟩

theorem relative_left_right_exact (p : LegalClauseBank) {F : Formula (Fin p.n)}
    (cs : List F) (size : p.rows.length=cs.length) (hd : cs.Nodup) (hc : ∀ C, C∈cs)
    (rel : ScopeMatch p cs size) (j : Nat) (hj : j<p.geometry.data.records.length) :
    let input_ := input cs hd hc p.npos
    let k := p.geometry.data.records.get ⟨j,hj⟩
    let rightRank := p.geometry.data.keys.dedup.idxOf k.2
    let dim := typed_geometry_dimensions p cs size hd hc rel
    let z : Fin (packed [] input_.live).length := ⟨j,dim.2.2 ▸ hj⟩
    k.1=(left input_.live z).val ∧ rightRank=(right input_.live z).val := by
  intro input_ k rightRank dim z
  let xs := ownedRows (emittedRows cs)
  have h : p.packedRecords.records=xs.map (fun q=>(q.1.val,fixedWireCode cs q.2)) :=
    actual_packed_records_exact p cs size hd hc rel
  have inside : j<xs.length := by rw [←List.length_map (f:=fun q=>(q.1.val,fixedWireCode cs q.2)),←h];exact hj
  let orig := xs.get ⟨j,inside⟩
  have ident : k=(orig.1.val,fixedWireCode cs orig.2) := by
    change p.packedRecords.records.get ⟨j,hj⟩=_
    simp only [List.get_eq_getElem]
    rw [get_equal h j hj (by simpa only [List.length_map] using inside),List.getElem_map]
    dsimp only [orig]
    rw [List.get_eq_getElem]
  have visible : (left input_.live z,right input_.live z)=
      (orig.1,orderedId cs hd hc orig.2) := by
    have own := packed_visible_pairs [] input_.live
    have z1 : ((packed [] input_.live).map (fun q=>(q.1,q.2.1)))[j]'(by simpa only [List.length_map] using z.isLt)
       = input_.live[j]'(by simpa only [bank_length] using z.isLt) := by
      exact get_equal own j _ _
    rw [List.getElem_map] at z1
    change (left input_.live z,right input_.live z)=_ at z1
    rw [z1]
    change (numberRows (emittedRows cs) (orderedId cs hd hc))[j]'(by
      simp [numberRows,xs,inside]) = _
    unfold numberRows
    rw [List.getElem_map]
    rfl
  have qr : p.geometry.data.keys.dedup = (inventory cs).map (fixedWireCode cs) := by
    change (p.packedRecords.records.map Prod.snd).dedup=_
    rw [h]
    dsimp only [xs]
    rw [flatten_map_projection,owned_projection,coded_inventory_exact cs hc]
  obtain ⟨l,r⟩ := Prod.mk.inj visible
  constructor
  · exact (congrArg Prod.fst ident).trans (congrArg Fin.val l.symm)
  · change p.geometry.data.keys.dedup.idxOf k.2=_
    rw [qr,congrArg Prod.snd ident]
    change ((inventory cs).map (fixedWireCode cs)).idxOf (fixedWireCode cs orig.2)=_
    rw [coded_ordinal_exact cs hd hc]
    exact congrArg Fin.val r.symm

#print axioms coded_owner_map
#print axioms actual_packed_records_exact
#print axioms typed_geometry_dimensions
#print axioms relative_left_right_exact
end
end SharpETH.Fixed.Producer

