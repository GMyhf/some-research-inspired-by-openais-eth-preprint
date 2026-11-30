import ActualVertexDispatch
import TypedVertexPrimitives
import SharpFixedConcreteNativeJob
import TypedGeometryCorrespondence

namespace SharpETH.Fixed.PreparedBank
open Paper7 Paper7.NativeDfsActive.History
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsNetwork.Directory.Creation (originWidth)
open SharpETH.Fixed.Producer SharpETH.Fixed.Incidence SharpETH.Fixed.Concrete
open SharpETH.Fixed.ConcreteNative SharpETH.Fixed.NativeIncidence SharpETH.Fixed.NativeCallbackBank
open SharpETH.Fixed.CodeNormalization
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section

section
variable (B : Nat) (p : LegalClauseBank) {F : Formula (Fin p.n)}
variable (rel : entireCodeRelation p.n p.rows F)
variable (canonical : physicallyCanonical p.rows) (hd : (orderedClauses rel).Nodup) (hc : ∀ C,C∈(orderedClauses rel))
variable (guard : ∀ j : Fin (((emittedRows (orderedClauses rel)).length+p.n)+((inventory (orderedClauses rel)).length+p.n)),
  arity (leftEnd (input (orderedClauses rel) hd hc p.npos)) (rightEnd (input (orderedClauses rel) hd hc p.npos)) j.val ≤ B)

def normalizedPrepared : NativePrepared B :=
  ⟨_,_,p.n,input (orderedClauses rel) hd hc p.npos,emittedKind (orderedClauses rel),guard,by have h:=p.npos;omega⟩

include canonical
private theorem counts_exact :
    p.allRows.length=(emittedRows (orderedClauses rel)).length ∧ p.geometry.R=(inventory (orderedClauses rel)).length ∧
    p.geometry.data.records.length=(packed [] (input (orderedClauses rel) hd hc p.npos).live).length :=
  typed_geometry_dimensions p (orderedClauses rel) (orderedClauses_length p rel).symm hd hc
    (canonical_scope_match p rel canonical)

theorem normalized_vertices_exact :
    raggedVertices p = (normalizedPrepared B p rel hd hc guard).nv := by
  obtain ⟨l,r,_⟩ := counts_exact p rel canonical hd hc
  change (p.allRows.length+p.n)+(p.geometry.R+p.n)=_
  rw [l,r]
  rfl

theorem normalized_width_exact :
    raggedWidth p = (normalizedPrepared B p rel hd hc guard).shape.width := by
  obtain ⟨_,_,e⟩ := counts_exact p rel canonical hd hc
  unfold raggedWidth
  rw [normalized_vertices_exact B p rel canonical hd hc guard,e]
  rfl

include hd hc
private theorem old_row_length (v : Fin (emittedRows (orderedClauses rel)).length)
    (h : v.val < p.allRows.length) :
    (p.allRows.get ⟨v.val,h⟩).length = ((emittedRows (orderedClauses rel)).get v).length := by
  have eq := all_coded_rows_exact p (orderedClauses rel) (orderedClauses_length p rel).symm hd hc
    (canonical_scope_match p rel canonical)
  have g : p.allRows[v.val]? = ((emittedRows (orderedClauses rel)).map (List.map (fixedWireCode (orderedClauses rel))))[v.val]? :=
    congrArg (fun l : List (List Word)=>l[v.val]?) eq
  rw [List.getElem?_eq_getElem h,List.getElem?_map,List.getElem?_eq_getElem v.isLt] at g
  exact (congrArg List.length (Option.some.inj g)).trans (List.length_map _)

private theorem clause_vars_degree (v : Fin (emittedRows (orderedClauses rel)).length)
    (h : v.val<p.rows.length) :
    ((emittedRows (orderedClauses rel)).get v).length =
     (variableOrder ((orderedClauses rel).get (Fin.cast (orderedClauses_length p rel).symm ⟨v.val,h⟩)).val).length := by
  let i : Fin p.rows.length := ⟨v.val,h⟩
  have hi := congrArg List.length
    (clause_codec_exact p (orderedClauses rel) (orderedClauses_length p rel).symm hd (canonical_scope_match p rel canonical) i)
  simp only [List.length_map] at hi
  have b := old_row_length p rel canonical hd hc v (by
    have n := (counts_exact p rel canonical hd hc).1
    omega)
  have eq : p.allRows[v.val]'(by
      have n := (counts_exact p rel canonical hd hc).1
      omega) = (p.address i).a.keys := by
    have g : v.val<p.clauseRows.length := by simp [LegalClauseBank.clauseRows,h]
    have gg : v.val<(p.clauseRows++p.chainRows).length := by
      rw [List.length_append]
      omega
    change (p.clauseRows++p.chainRows)[v.val]'gg = _
    rw [List.getElem_append_left g]
    change ((List.finRange p.rows.length).map (fun j=>(p.address j).a.keys))[v.val]'g = _
    rw [List.getElem_map,List.getElem_finRange]
    apply congrArg (fun j : Fin p.rows.length => (p.address j).a.keys)
    exact Fin.ext rfl
  have hl := congrArg List.length eq
  rw [List.get_eq_getElem] at b
  rw [hl] at b
  unfold clauseWires at hi
  rw [List.length_map,List.length_attach] at hi
  exact b.symm.trans hi

omit canonical in
private theorem normalized_signatures_formula
    (j : Fin (normalizedPrepared B p rel hd hc guard).nv) :
    (normalizedPrepared B p rel hd hc guard).signatures j =
      degreePredicate (R:=(inventory (orderedClauses rel)).length) (n:=p.n) (emittedKind (orderedClauses rel)) B j
        (arity (leftEnd (input (orderedClauses rel) hd hc p.npos)) (rightEnd (input (orderedClauses rel) hd hc p.npos)) j.val) := rfl

/-- Compare raw and typed signatures by the four physical vertex blocks. -/
theorem normalized_signature_exact
    (j : Fin (normalizedPrepared B p rel hd hc guard).nv) :
    let v := Fin.cast (normalized_vertices_exact B p rel canonical hd hc guard).symm j
    rowSignature B ⟨p,v⟩ = (normalizedPrepared B p rel hd hc guard).signatures j := by
  let q := input (orderedClauses rel) hd hc p.npos
  have hm := orderedClauses_length p rel
  obtain ⟨hL,hR,_⟩ := counts_exact p rel canonical hd hc
  rw [normalized_signatures_formula B p rel hd hc guard]
  change Fin (((emittedRows (orderedClauses rel)).length+p.n)+((inventory (orderedClauses rel)).length+p.n)) at j
  refine Fin.addCases (fun z=>?_) (fun z=>?_) j
  · refine Fin.addCases (fun v=>?_) (fun v=>?_) z
    · have old : v.val<p.allRows.length := by omega
      have d := left_old_degree (orderedClauses rel) hd hc p.npos v
      have ld := old_row_length p rel canonical hd hc v old
      simp only [List.get_eq_getElem] at ld
      by_cases cl : v.val<p.rows.length
      · have ct : v.val<(orderedClauses rel).length := by omega
        have c := exact_clause_signature B p rel canonical ⟨v.val,cl⟩
        have deg := clause_vars_degree p rel canonical hd hc v cl
        simp only [rowSignature,Fin.coe_cast,Fin.coe_castAdd,cl,dif_pos]
        rw [c,←deg]
        simp [
          degreePredicate,Fin.addCases_left,Fin.addCases_right,emittedKind,ct,d]
      · have nt : ¬v.val<(orderedClauses rel).length := by omega
        simp [rowSignature,cl,old,degreePredicate,Fin.addCases_left,Fin.addCases_right,emittedKind,nt,d,ld]
    · have ncl : ¬(emittedRows (orderedClauses rel)).length+v.val < p.rows.length := by
        have z : p.rows.length≤p.allRows.length := by
          simp [LegalClauseBank.allRows,LegalClauseBank.clauseRows]
        omega
      have no : ¬(emittedRows (orderedClauses rel)).length+v.val<p.allRows.length := by omega
      have left : (emittedRows (orderedClauses rel)).length+v.val<p.allRows.length+p.n := by omega
      have d := left_neutral_degree (orderedClauses rel) hd hc p.npos v
      simp [rowSignature,ncl,no,left,leftBound,degreePredicate,Fin.addCases_left,Fin.addCases_right,d]
  · have ccap : p.rows.length≤p.allRows.length := by
      simp [LegalClauseBank.allRows,LegalClauseBank.clauseRows]
    have ncl (s : Nat) : ¬(emittedRows (orderedClauses rel)).length+p.n+s<p.rows.length := by omega
    have no (s : Nat) : ¬(emittedRows (orderedClauses rel)).length+p.n+s<p.allRows.length := by omega
    have nl (s : Nat) : ¬(emittedRows (orderedClauses rel)).length+p.n+s<p.allRows.length+p.n := by omega
    refine Fin.addCases (fun v=>?_) (fun v=>?_) z
    · have hr : (emittedRows (orderedClauses rel)).length+p.n+v.val<p.allRows.length+p.n+p.geometry.R := by omega
      have dr := right_region_degree (orderedClauses rel) hd hc p.npos (Fin.castAdd p.n v)
      simp only [Fin.coe_castAdd,if_pos v.isLt] at dr
      simp [rowSignature,ncl,no,nl,hr,degreePredicate,Fin.addCases_left,Fin.addCases_right,leftBound,rightOldBound,dr,v.isLt]
    · have hr : ¬(emittedRows (orderedClauses rel)).length+p.n+((inventory (orderedClauses rel)).length+v.val) <
        p.allRows.length+p.n+p.geometry.R := by omega
      have dr := right_region_degree (orderedClauses rel) hd hc p.npos (Fin.natAdd (inventory (orderedClauses rel)).length v)
      have na : ¬(inventory (orderedClauses rel)).length+v.val<(inventory (orderedClauses rel)).length := by omega
      simp only [Fin.coe_natAdd,if_neg na] at dr
      simp [rowSignature,ncl,no,nl,hr,degreePredicate,Fin.addCases_left,Fin.addCases_right,leftBound,rightOldBound,dr]

theorem normalized_metadata_exact :
    rawMetadataFile B p =
      sourceFile (normalizedPrepared B p rel hd hc guard).shape
        (normalizedPrepared B p rel hd hc guard).signatures p.n := by
  let x := normalizedPrepared B p rel hd hc guard
  have h := normalized_vertices_exact B p rel canonical hd hc guard
  unfold rawMetadataFile sourceFile records
  apply congrArg (fun l=>pair (tally p.n) (serial l))
  apply List.ext_getElem
  · simp [h]
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_finRange,List.getElem_ofFn]
    unfold rowRecord vertexId
    rw [normalized_width_exact B p rel canonical hd hc guard]
    change pair (CircuitEncoding.Code.field x.shape.width i) _ =
      pair (CircuitEncoding.Code.field x.shape.width i) _
    congr 1
    apply congrArg Signature.code
    exact normalized_signature_exact B p rel canonical hd hc guard ⟨i,by simpa [x,records] using hj⟩

#print axioms normalized_width_exact
#print axioms normalized_signature_exact
#print axioms normalized_metadata_exact
end
end
end SharpETH.Fixed.PreparedBank






