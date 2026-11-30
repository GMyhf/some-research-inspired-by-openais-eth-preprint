import ActualVertexRecord
import SharpFixedConcreteNative
import CanonicalScopeDischarge
import SharpFixedClauseOrdinals
set_option linter.unusedSimpArgs false
namespace SharpETH.Fixed.PreparedBank
noncomputable section
open SharpETH.Fixed.Producer
theorem clauseFlags_match_requirements (B : Nat) (a : ExternalClause)
    (lits : List (Nat × Bool))
    (binding : ∀ j : Fin B, ∀ b,
      (∃ c∈a.p.rows.get a.p.c, c/2=variableAt B j a ∧ decide (c%2=1)=b) ↔
      (j.val,b)∈lits) :
    clauseFlags B a = requirements B lits := by
  unfold clauseFlags requirements
  apply congrArg List.ofFn
  funext i
  unfold hit
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (exists_congr (fun c=>by rw [signed_hit_iff])).trans (binding (flagIndex i) (flagSign i))

theorem clauseSignature_match (B : Nat) (a : ExternalClause) (lits : List (Nat × Bool))
    (binding : ∀ j : Fin B, ∀ b,
      (∃ c∈a.p.rows.get a.p.c, c/2=variableAt B j a ∧ decide (c%2=1)=b) ↔
      (j.val,b)∈lits) :
    clauseSignature B a = signed B a.keys.length lits := by
  unfold clauseSignature signed
  rw [clauseFlags_match_requirements B a lits binding]

#print axioms clauseSignature_match

end
end SharpETH.Fixed.PreparedBank

namespace SharpETH.Fixed.PreparedBank
open SharpETH.Fixed SharpETH.Fixed.Producer SharpETH.Fixed.Concrete
open SharpETH.Fixed.CodeNormalization

theorem code_sign {n : Nat} (l : Fin n × Bool) :
    decide (encodePair l % 2=1) = l.2 := by
  obtain ⟨v,b⟩ := l
  cases b <;> simp [encodePair,Bool.toNat]

theorem exact_clause_polarities (p : LegalClauseBank) {F : Formula (Fin p.n)}
    (r : entireCodeRelation p.n p.rows F) (canonical : physicallyCanonical p.rows)
    (i : Fin p.rows.length) (v : Fin p.n) (b : Bool) :
    let C := ((orderedClauses r).get (Fin.cast (orderedClauses_length p r).symm i)).val
    (∃ c ∈ p.rows.get i,c/2=v.val ∧ decide (c%2=1)=b) ↔ (v,b)∈C := by
  intro C
  rw [← physical_row_reencodes p r canonical i]
  simp only [clauseCodes,Finset.mem_sort,Finset.mem_image]
  constructor
  · rintro ⟨_,⟨l,hl,rfl⟩,hv,hb⟩
    rw [code_variable] at hv
    rw [code_sign] at hb
    have h : l=(v,b) := Prod.ext (Fin.ext hv) hb
    exact h ▸ hl
  · intro h
    exact ⟨encodePair (v,b),⟨(v,b),h,rfl⟩, code_variable _, code_sign _⟩

theorem port_variables_exact (p : LegalClauseBank) {F : Formula (Fin p.n)}
    (r : entireCodeRelation p.n p.rows F) (canonical : physicallyCanonical p.rows)
    (i : Fin p.rows.length) :
    let C := ((orderedClauses r).get (Fin.cast (orderedClauses_length p r).symm i)).val
    portVariables (p.address i).a = (variableOrder C).map Fin.val := by
  intro C
  unfold portVariables
  change (List.range p.n).filter (p.address i).a.hasVar = _
  rw [←List.map_coe_finRange p.n,List.filter_map]
  congr 1
  unfold variableOrder
  apply List.filter_congr
  intro j _
  apply Bool.eq_iff_iff.mpr
  simpa [ExternalClause.hasVar] using canonical_scope_match p r canonical i j

#print axioms exact_clause_polarities
#print axioms port_variables_exact
theorem exact_clause_signature (B : Nat) (p : LegalClauseBank) {F : Formula (Fin p.n)}
    (r : entireCodeRelation p.n p.rows F) (canonical : physicallyCanonical p.rows)
    (i : Fin p.rows.length) :
    let C := ((orderedClauses r).get (Fin.cast (orderedClauses_length p r).symm i)).val
    let a := (p.address i).a
    clauseSignature B a =
      SharpETH.Fixed.PreparedBank.signed B (variableOrder C).length
        (ordinalLiterals C C.toList) := by
  intro C a
  have pp : portVariables a = (variableOrder C).map Fin.val := port_variables_exact p r canonical i
  have len : a.keys.length = (variableOrder C).length := by
    simp only [ExternalClause.keys,List.length_map]
    change (portVariables a).length = _
    rw [pp,List.length_map]
  rw [← len]
  apply clauseSignature_match
  intro j b
  by_cases inside : j.val < (variableOrder C).length
  · let u : Fin (variableOrder C).length := ⟨j.val,inside⟩
    let v : Fin p.n := (variableOrder C).get u
    let h : j.val < (portVariables a).length := by simpa [pp] using inside
    have ve : variableAt B j a = v.val := by
      rw [variableAt_real B j a h]
      have e : (portVariables a)[j.val]? = ((variableOrder C).map Fin.val)[j.val]? := 
        congrArg (fun l : List Nat=>l[j.val]?) pp
      rw [List.getElem?_eq_getElem h,List.getElem?_map,List.getElem?_eq_getElem inside] at e
      exact Option.some.inj e
    have vi : (variableOrder C).idxOf v = j.val := by
      exact List.get_idxOf (variableOrder_nodup C) u
    rw [ve]
    change (∃ c∈p.rows.get i,c/2=v.val ∧ decide (c%2=1)=b) ↔ _
    have can : (∃ c∈p.rows.get i,c/2=v.val ∧ decide (c%2=1)=b) ↔ (v,b)∈C :=
      exact_clause_polarities p r canonical i v b
    rw [can]
    unfold ordinalLiterals
    constructor
    · intro hv
      exact List.mem_map.mpr ⟨(v,b),Finset.mem_toList.mpr hv,by simp [vi]⟩
    · intro hj
      obtain ⟨l,hl,eq⟩ := List.mem_map.mp hj
      have hh := Prod.mk.inj eq
      have m : l.1∈variableOrder C :=
        (mem_variableOrder ..).mpr (Finset.mem_image.mpr ⟨l,Finset.mem_toList.mp hl,rfl⟩)
      have cap := List.idxOf_lt_length_iff.mpr m
      have getv := List.idxOf_get (a:=l.1) (l:=variableOrder C) cap
      have pos : (variableOrder C).idxOf l.1=j.val := hh.1
      have e : l.1=v := by
        have opt : (variableOrder C)[(variableOrder C).idxOf l.1]?=some l.1 := by
          rw [List.getElem?_eq_getElem cap]
          exact congrArg some getv
        rw [pos,List.getElem?_eq_getElem inside] at opt
        exact (Option.some.inj opt).symm
      have pair_eq : l=(v,b) := Prod.ext e hh.2
      exact pair_eq ▸ Finset.mem_toList.mp hl
  · have outside : (portVariables a).length≤j.val := by simpa [pp] using Nat.le_of_not_gt inside
    rw [variableAt_pad B j a outside]
    apply iff_of_false
    · rintro ⟨c,hc,hv,_⟩
      exact (Nat.ne_of_lt ((p.address i).valid c hc)) hv
    · intro hj
      obtain ⟨l,hl,eq⟩ := List.mem_map.mp hj
      have m : l.1∈variableOrder C :=
        (mem_variableOrder ..).mpr (Finset.mem_image.mpr ⟨l,Finset.mem_toList.mp hl,rfl⟩)
      have cap := List.idxOf_lt_length_iff.mpr m
      have pos : (variableOrder C).idxOf l.1=j.val := congrArg Prod.fst eq
      rw [pos] at cap
      exact inside cap

#print axioms exact_clause_signature

end SharpETH.Fixed.PreparedBank



namespace SharpETH.Fixed.PreparedBank
open Paper7 Paper7.NativeDfsActive.History
open SharpETH.Fixed.Concrete SharpETH.Fixed.ConcreteNative SharpETH.Fixed.NativeIncidence SharpETH.Fixed.Incidence
open SharpETH.Fixed.Producer
open Paper7.NativeDfsNetwork.Directory.Creation (originWidth)

section
variable {n : Nat} {F : Formula (Fin n)}
variable (cs : List F) (hd : cs.Nodup) (hc : ∀ C,C∈cs) (hn : 0<n)

theorem left_old_degree (v : Fin (emittedRows cs).length) :
    arity (leftEnd (input cs hd hc hn)) (rightEnd (input cs hd hc hn)) v.val =
       ((emittedRows cs).get v).length := by
  let q := input cs hd hc hn
  let u : Fin ((emittedRows cs).length+n) := Fin.castAdd n v
  let a : Fin (edges q)→Bool := fun _=>false
  change arity (leftEnd q) (rightEnd q) u.val = _
  rw [left_arity]
  have e : (localWord (leftEnd q) u a).length = ((emittedRows cs).get v).length := by
    change (localWord (appendNeutral (left (actualRows cs hd hc)) n) u a).length = _
    dsimp [u]
    rw [neutral_preserves_old_arity]
    simp only [localWord,List.length_map]
    rw [← List.length_map (f:=tagAt (actualRows cs hd hc)),left_filter_is_bank_slice,
      packed_owner_count]
    exact number_owner_count (emittedRows cs) (orderedId cs hd hc) v
  simpa only [localWord,List.length_map,NativePhysicalSlots.slots,
    NativeDfsNetwork.PortWords.incidents] using e

theorem left_neutral_degree (v : Fin n) :
    arity (leftEnd (input cs hd hc hn)) (rightEnd (input cs hd hc hn))
      ((emittedRows cs).length+v.val) = 1 := by
  let q := input cs hd hc hn
  let u : Fin ((emittedRows cs).length+n) := Fin.natAdd (emittedRows cs).length v
  let a : Fin (edges q)→Bool := fun _=>false
  change arity (leftEnd q) (rightEnd q) u.val = _
  rw [left_arity]
  have e : (localWord (leftEnd q) u a).length=1 :=
    neutral_has_unary_arity (left (actualRows cs hd hc)) n v a
  simpa only [localWord,List.length_map,NativePhysicalSlots.slots,
    NativeDfsNetwork.PortWords.incidents] using e

theorem right_region_degree (v : Fin ((inventory cs).length+n)) :
    arity (leftEnd (input cs hd hc hn)) (rightEnd (input cs hd hc hn))
      ((emittedRows cs).length+n+v.val) =
        if v.val<(inventory cs).length then 2 else 1 := by
  let q := input cs hd hc hn
  let a : Fin (edges q)→Bool := fun _=>false
  change arity (leftEnd q) (rightEnd q) _ = _
  rw [right_arity]
  have e := physical_guard_right cs hd hc v a
  simpa only [localWord,List.length_map,NativePhysicalSlots.slots,
    NativeDfsNetwork.PortWords.incidents] using e

#print axioms left_old_degree
#print axioms left_neutral_degree
#print axioms right_region_degree
end
end SharpETH.Fixed.PreparedBank


