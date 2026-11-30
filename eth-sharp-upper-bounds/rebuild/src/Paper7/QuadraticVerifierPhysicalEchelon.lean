import Paper7.QuadraticVerifierPhysicalSweep

namespace Paper7.QuadraticVerifier.RankReduction.Physical

def curved (q : Poly n):Bool:=(crossPivot q).isSome

theorem selected_rows (fuel : ℕ) (qs : List (Poly n)) (enough:qs.length≤fuel):
    (sortedRows fuel qs).filter curved=(echelonAux fuel qs enough).quad ∧
    (sortedRows fuel qs).filter (fun q=>!curved q)=(echelonAux fuel qs enough).lin:=by
  induction fuel generalizing qs with
  | zero=>
    have nil:qs=[]:=List.length_eq_zero_iff.mp (by omega);subst qs;exact ⟨rfl,rfl⟩
  | succ fuel ih=>
    cases qs with
    | nil=>exact ⟨rfl,rfl⟩
    | cons p qs=>
      have len:qs.length≤fuel:=by simpa using enough
      cases h:crossPivot p with
      | none=>
        have hz:(seek p (columns n)).1=none:=h
        have rem:qs.map (clear p)=qs:=by
          have id_:(clear p)=id:=funext (fun q=>clear_none p q h)
          rw [id_,List.map_id]
        have rec_:=ih qs len
        dsimp only [echelonAux];split
        · simpa [sortedRows,rem,curved,h] using rec_
        · next c hi=>rw [hz] at hi;contradiction
      | some c=>
        have hz:(seek p (columns n)).1=some c:=h
        let rs:=(clearRows c p qs).1
        have rem:qs.map (clear p)=rs:=by
          rw [show (clear p)=clearColumn c p from funext (fun q=>clear_some p q h)]
          exact (clearRows_eq ..).symm
        have size_:rs.length≤fuel:=by rw [←rem,List.length_map];exact len
        have rec_:=ih rs size_
        dsimp only [echelonAux];split
        · next hi=>rw [hz] at hi;contradiction
        · next t hi=>
          have same:c=t:=Option.some.inj (hz.symm.trans hi);subst t
          simpa [sortedRows,rem,rs,curved,h] using rec_

theorem final_echelon (qs : List (Poly n)):
    (sortedRows qs.length qs).filter curved=(echelon qs).quad ∧
    (sortedRows qs.length qs).filter (fun q=>!curved q)=(echelon qs).lin:=selected_rows _ _ le_rfl

theorem row_count (fuel : ℕ) (qs : List (Poly n)) (enough:qs.length≤fuel):(sortedRows fuel qs).length=qs.length:=by
  induction fuel generalizing qs with
  | zero=>have nil:qs=[]:=List.length_eq_zero_iff.mp (by omega);subst qs;rfl
  | succ fuel ih=>
    cases qs with
    | nil=>rfl
    | cons p qs=>
      have len:qs.length≤fuel:=by simpa using enough
      rw [sortedRows,List.length_cons,ih _ (by simpa only [List.length_map] using len),List.length_map,List.length_cons]

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.final_echelon

