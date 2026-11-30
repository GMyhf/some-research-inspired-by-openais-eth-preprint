import Paper7.BackdoorPhysicalTrial

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Search
open Scan

theorem stop_index (N:ℕ) (positive:0<N) (f:ℕ→Bool):
    ∃p,p<N ∧ (∀j < p,f j=false) ∧ (f p=true ∨ p+1=N):=by
  let P:=fun j=>j<N ∧ (f j=true ∨ j+1=N)
  have ex:∃i,P i:=⟨N-1,by change N-1<N ∧ _;exact ⟨by omega,Or.inr (by omega)⟩⟩
  let j:=Nat.find ex
  obtain ⟨small,done_⟩:=Nat.find_spec ex
  refine ⟨j,small,?_,done_⟩;intro i hi
  apply Bool.eq_false_iff.mpr;intro live;exact (Nat.find_min ex hi) ⟨hi.trans small,Or.inl live⟩

theorem state_some (s:State n):(state s).isSome=s.1:=by rcases s with ⟨a,B⟩;cases a <;>rfl
theorem trial_live (L:Input n r) (A:Support n) (ds:List (Fin 3)):
    (result L A ds).1=(output L (route L A (some ∅) ds)).isSome:=by rw [←result_option,state_some]

theorem trial_valid (L:Input n r) (A:Support n) (ds:List (Fin 3)) (ok:(result L A ds).1=true):
    let B:=(result L A ds).2;B⊆A ∧ B.card≤ds.length ∧ Low L B:=by
  let B:=(result L A ds).2
  have yes:output L (route L A (some ∅) ds)=some B:=by rw [←result_option,state,if_pos ok]
  obtain ⟨seen,low⟩:=(output_iff L _ B).mp yes
  obtain ⟨_,inc,small⟩:=route_sound L A ∅ B ds (Finset.empty_subset _) seen
  exact ⟨inc,by simpa only [Finset.card_empty,Nat.zero_add] using small,low⟩

theorem final_status (L:Input n r) (A:Support n) (b p:ℕ) (hp:p<3^b)
    (old:∀i < p,(result L A (Trits.word b i)).1=false)
    (last:(result L A (Trits.word b p)).1=true ∨ p+1=3^b):
    (result L A (Trits.word b p)).1=true ↔ ∃T:Support n,T⊆A ∧ T.card≤b ∧ Low L T:=by
  rw [←Trits.solutions]
  constructor
  · intro yes;exact ⟨p,hp,(trial_live L A _).symm.trans yes⟩
  · rintro ⟨j,hj,live⟩
    have on_:(result L A (Trits.word b j)).1=true:=(trial_live L A _).trans live
    rcases last with got|end_
    · exact got
    · by_cases early:j<p
      · exact False.elim (Bool.false_ne_true ((old j early).symm.trans on_))
      · have eq:j=p:=by omega
        exact eq ▸ on_

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Search
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Search.final_status
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Search.trial_valid
