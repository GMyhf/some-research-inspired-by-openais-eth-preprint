import Paper7.OrdinaryMenuMarkerFixing
import Paper7.FourCloneMomentScoreTrace

/-! The same integer scores used to choose the common unary pins are
evaluated by the instrumented search. A pair term uses at most four bits;
both signs and every partial score have an explicit finite integer bound. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open FourCloneMoment
open scoped Classical BigOperators
variable {n m:ℕ} (sizes:Fin m→ℕ) (S:(j:Fin m)→Sheet (Fin (sizes j)) n)
def run:=Conditional.fixes (by decide:0<2) (terms sizes S) (fun _=>none) (List.finRange n)
theorem selected:(run sizes S).1=fun i=>some (assign sizes S i):=
  (Conditional.final_value ..).trans (Conditional.completed ..)
theorem visited:(run sizes S).2≤1+n*(6+4*(1+40*(∑j:Fin m,sizes j*sizes j))):=by
  have h:=Conditional.final_price (by decide:0<2) (terms sizes S) (fun _=>none) (List.finRange n)
  rw [List.length_finRange,paid_terms] at h
  apply h.trans;unfold Conditional.searchCharge Conditional.scoreCost;ring_nf;omega

theorem Row.pair_absolute (d e:Row n) (v:(d.pairTerm e).used→Fin 2):|(d.pairTerm e).value v|≤16:=by
  let z:Tape n:=fun i=>if h:i∈d.support∪e.support then v ⟨i,h⟩ else 0
  change |d.center z*e.center z|≤16;rw [abs_mul]
  obtain ⟨d₀,d₁⟩:=d.bounded z;obtain ⟨e₀,e₁⟩:=e.bounded z
  exact (mul_le_mul (abs_le.mpr ⟨d₀,d₁⟩) (abs_le.mpr ⟨e₀,e₁⟩) (abs_nonneg _) (by decide:0≤(4:ℤ))).trans_eq (by norm_num)

theorem term_small (t:Conditional.Term n 2 4) (member:t∈terms sizes S) (v:t.used→Fin 2):|t.value v|≤16:=by
  obtain ⟨j,_,rows⟩:=List.mem_flatMap.mp member
  obtain ⟨i,_,cols⟩:=List.mem_flatMap.mp rows
  obtain ⟨k,eq_⟩:=List.mem_ofFn.mp cols
  subst t;exact Row.pair_absolute _ _ v

theorem contribution (x:Conditional.Seed n 2) (t:Conditional.Term n 2 4) (small:∀v,|t.value v|≤16):
    |Conditional.term x t|≤256:=by
  change |(2:ℤ)^(4-t.used.card)*∑v:t.used→Fin 2,t.value (Conditional.fill x t v)|≤256
  rw [abs_mul,abs_pow,abs_of_nonneg (by decide:0≤(2:ℤ))]
  have b:(∑v:t.used→Fin 2,|t.value (Conditional.fill x t v)|)≤(2:ℤ)^t.used.card*16:=by
    apply (Finset.sum_le_sum (fun v _=>small (Conditional.fill x t v))).trans_eq;simp
  calc _≤(2:ℤ)^(4-t.used.card)*((2:ℤ)^t.used.card*16):=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans b) (by positivity)
       _=256:=by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel t.bound];norm_num

theorem partial_cost (x:Conditional.Seed n 2) (ls:List (Conditional.Term n 2 4))
    (kept:∀t∈ls,t∈terms sizes S):|Conditional.score ls x|≤256*(ls.length:ℤ):=by
  induction ls with
  | nil=>simp [Conditional.score]
  | cons t ls ih=>
    have a:=contribution x t (term_small sizes S t (kept t List.mem_cons_self))
    have b:=ih (fun v hv=>kept v (List.mem_cons_of_mem _ hv))
    change |Conditional.term x t+Conditional.score ls x|≤256*((ls.length:ℤ)+1)
    exact (abs_add_le ..).trans ((add_le_add a b).trans_eq (by ring))

end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.visited
#print axioms Paper7.OrdinaryMenuMarkers.partial_cost
