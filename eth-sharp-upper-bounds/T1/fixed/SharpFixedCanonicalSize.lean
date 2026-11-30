import SharpFixedCodeRoundtrip

namespace SharpETH.Fixed.CodeNormalization

theorem complete_distinct_length_le_rows {n : Nat} {rows : SharpUpper.Canonical.Rows}
    {F : Formula (Fin n)} (r : entireCodeRelation n rows F)
    (cs : List F) (hd : cs.Nodup) (complete : ∀ c : F, c ∈ cs) : cs.length ≤ rows.length := by
  classical
  have hmeta : cs.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    exact fun c => List.mem_toFinset.mpr (complete c)
  have hc : cs.length = F.card := by
    rw [← List.toFinset_card_of_nodup hd, hmeta]
    exact Fintype.card_coe F
  rw [hc, congrArg Finset.card (relation_decodes_formula n rows F r)]
  unfold decodeFormula
  simpa using (List.toFinset_card_le (l := rows.attach.map (fun row => decodeRow n row.val (relation_legal n rows F r row.val row.property))))

#print axioms complete_distinct_length_le_rows
end SharpETH.Fixed.CodeNormalization


