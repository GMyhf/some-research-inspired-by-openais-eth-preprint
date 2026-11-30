import Paper7.QuadraticVerifierPhysicalEchelon
import Paper7.QuadraticVerifierRankTapeActions

namespace Paper7.QuadraticVerifier.RankReduction.Physical

theorem least_linear (q : Poly n) (i : Fin n):QuadraticVerifier.pivot (affinePart q)=some i ↔
    (affinePart q).l i=1 ∧ ∀j : Fin n,j < i→(affinePart q).l j=0:=by
  let a:=affinePart q;let support:=Finset.univ.filter (fun j=>a.l j=1)
  change (if h:support.Nonempty then some (support.min' h) else none)=some i ↔ _
  by_cases ok:support.Nonempty
  · rw [dif_pos ok,Option.some.injEq];constructor
    · intro same
      have hit:=Finset.mem_filter.mp (Finset.min'_mem support ok)
      refine ⟨same ▸ hit.2,?_⟩;intro j hj
      rcases field_zero_or_one (a.l j) with z|one
      · exact z
      · have bound:=Finset.min'_le support j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,one⟩)
        rw [same] at bound;exact False.elim (hj.not_ge bound)
    · rintro ⟨one,all_⟩
      apply le_antisymm (Finset.min'_le support i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,one⟩))
      apply Finset.le_min';intro j hj;by_contra! early
      have zero:=all_ j early;have hit: (affinePart q).l j=1:=(Finset.mem_filter.mp hj).2
      rw [zero] at hit;exact zero_ne_one hit
  · rw [dif_neg ok];constructor
    · intro bad;contradiction
    · rintro ⟨hit,_⟩;exact False.elim (ok ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩⟩)

def flagged (q : Poly n):Bool:=!curved q && ((QuadraticVerifier.pivot (affinePart q)).isSome || Tape.bit q.c)
def resultRow (q : Poly n):Tape.Decision n:=match QuadraticVerifier.pivot (affinePart q) with
  | some i=>.solve (Tape.encode q) i
  | none=>.stop
def answer (rows : List (Poly n)):Tape.Decision n:=(rows.find? flagged).elim .done resultRow

theorem inspected (rows : List (Poly n)):answer rows=
    (Tape.inspectTape n ((rows.filter (fun q=>!curved q)).map Tape.encode)).1:=by
  induction rows with
  | nil=>rfl
  | cons r rs ih=>
    have control:= (Tape.pivotTape_exact r).1
    have constant_:= (Tape.readC_exact r).result
    cases c:curved r with
    | true=>simpa only [answer,List.find?_cons,flagged,c,Bool.not_true,Bool.false_and,List.filter_cons,
        Bool.false_eq_true,if_false] using ih
    | false=>
      cases h:QuadraticVerifier.pivot (affinePart r) with
      | some i=>simp [answer,flagged,c,h,resultRow,Tape.inspectTape,control]
      | none=>cases y:Tape.bit r.c <;>simp [answer,flagged,c,h,resultRow,Tape.inspectTape,control,constant_,y] at ih ⊢;exact ih

def selected (qs : List (Poly n)):Option (Fin qs.length):=(List.finRange qs.length).find? (fun i=>flagged qs[i.val])

theorem selected_iff (qs : List (Poly n)) (i : Fin qs.length):selected qs=some i ↔
    flagged qs[i.val]=true ∧ ∀j : Fin qs.length,j.val < i.val→flagged qs[j.val]=false:=by
  unfold selected;rw [first_min _ Fin.val _ (List.pairwise_lt_finRange _)]
  simp only [List.mem_finRange,true_and,forall_const]

theorem selected_answer (qs : List (Poly n)):answer qs=(selected qs).elim .done (fun i=>resultRow qs[i.val]):=by
  have eq:qs.find? flagged=(selected qs).map qs.get:=by
    have h:=List.find?_map (p:=flagged) (f:=qs.get) (l:=List.finRange qs.length)
    rw [List.finRange_map_get] at h;exact h
  rw [answer,eq];cases selected qs <;>rfl

theorem stage_action (qs : List (Poly n)):answer (sortedRows qs.length qs)=
    Tape.tag (inspect (echelon qs).lin (echelon qs).affine):=by
  rw [inspected,(final_echelon qs).2]
  exact (Tape.inspectTape_exact _ _).1

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.stage_action

