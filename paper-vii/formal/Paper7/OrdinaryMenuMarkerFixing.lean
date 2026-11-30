import Paper7.OrdinaryMenuMarkerVariance
/-! The conditional fixing objective is an explicit list of squared-count
summands. Every summand reads at most four of the actual marker bits. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open MainAverage FourCloneMoment FourCloneMoment.LocalLaw
open scoped BigOperators Classical
variable {n:ℕ}
def Row.pairTerm (d e:Row n):Conditional.Term n 2 4 where
  used:=d.support∪e.support
  bound:=(Finset.card_union_le ..).trans (Nat.add_le_add d.support_size e.support_size)
  value x:=
    let bits:Tape n:=fun i=>if h:i∈d.support∪e.support then x ⟨i,h⟩ else 0
    d.center bits*e.center bits

theorem Row.pair_value (d e:Row n) (x:Tape n):Conditional.valueAt (d.pairTerm e) x=d.center x*e.center x:=by
  let bits:Tape n:=fun i=>if h:i∈d.support∪e.support then x i else 0
  change d.center bits*e.center bits=_
  apply congrArg₂ (·*·)
  · apply d.local_;intro j hj;exact dif_pos (Finset.mem_union_left _ hj)
  · apply e.local_;intro j hj;exact dif_pos (Finset.mem_union_right _ hj)

def Sheet.terms {m:ℕ} (S:Sheet (Fin m) n):List (Conditional.Term n 2 4):=
  (List.finRange m).flatMap (fun i=>List.ofFn (fun j=> (S.row i).pairTerm (S.row j)))

theorem Sheet.terms_length {m:ℕ} (S:Sheet (Fin m) n):S.terms.length=m*m:=by
  simp [terms,List.length_flatMap]
theorem Sheet.pair_sum {m:ℕ} (S:Sheet (Fin m) n) (x:Tape n):Conditional.whole S.terms x=S.total x^2:=by
  unfold Sheet.terms Conditional.whole;rw [List.map_flatMap,List.flatMap_def,List.sum_flatten]
  simp only [List.map_map,Function.comp_def,List.map_ofFn,Fin.sum_ofFn,Row.pair_value,←Fin.sum_univ_def]
  simp only [total,pow_two,Finset.sum_mul,Finset.mul_sum];rw [Finset.sum_comm]

variable {m:ℕ} (sizes:Fin m→ℕ) (S:(j:Fin m)→Sheet (Fin (sizes j)) n)
def terms:= (List.finRange m).flatMap (fun j=>(S j).terms)
def assign:Tape n:=Conditional.output (terms sizes S) (by decide)
theorem paid_terms: (terms sizes S).length=∑j:Fin m,sizes j*sizes j:=by
  simp only [terms,List.length_flatMap,Sheet.terms_length,←Fin.sum_univ_def]
theorem all_visits (t:Conditional.Term n 2 4):Fintype.card (t.used→Fin 2)≤16:=Conditional.local_visits t (by decide)
theorem cost (x:Tape n):Conditional.whole (terms sizes S) x=∑j,(S j).total x^2:=by
  unfold terms Conditional.whole;rw [List.map_flatMap,List.flatMap_def,List.sum_flatten]
  simp only [List.map_map,Function.comp_def,←Fin.sum_univ_def]
  exact Finset.sum_congr rfl (fun j _=>(S j).pair_sum x)

theorem fixed_energy:∑j,(S j).total (assign sizes S)^2≤64*(∑j,sizes j:ℕ):=by
  have hit:=Conditional.output_mean (by decide:0<2) (terms sizes S)
  have h (x:Tape n):(Conditional.whole (terms sizes S) x:ℚ)=∑j,((S j).total x:ℚ)^2:=by rw [cost];push_cast;rfl
  simp_rw [h] at hit;rw [mean_sum] at hit
  have upper:∑j,mean (fun x:Tape n=>((S j).total x:ℚ)^2)≤64*(∑j,sizes j:ℕ):=by
    calc _≤∑j,64*(sizes j:ℚ):=Finset.sum_le_sum (fun j _=>by simpa using (S j).variance)
         _=_:=by push_cast;rw [Finset.mul_sum]
  exact_mod_cast hit.trans upper
theorem each {j:Fin m}:((S j).total (assign sizes S))^2≤64*(∑i,sizes i:ℕ):=by
  exact (Finset.single_le_sum (f:=fun i=>((S i).total (assign sizes S))^2)
    (fun _ _=>sq_nonneg _) (Finset.mem_univ j)).trans (fixed_energy sizes S)
end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.fixed_energy
