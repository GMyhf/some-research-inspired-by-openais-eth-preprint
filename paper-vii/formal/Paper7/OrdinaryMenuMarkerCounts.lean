import Paper7.OrdinaryMenuMarkerFixing
import Paper7.FourCloneMomentScoreTrace
/-! The deterministic fixed assignment gives an actual lower count of bad
rows at each retained address. Its integer objective counts one or two
quarters of probability per original marker test. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open FourCloneMoment
open scoped Classical BigOperators
variable {n:ℕ} {I J:Type} [Fintype I] [Fintype J]
def Sheet.along (S:Sheet I n) (e:J≃I):Sheet J n where
  row j:=S.row (e j)
  left:=S.left.comp e.injective
  right:=fun a b=>e.injective (S.right a b)
def Sheet.hits (S:Sheet I n) (x:Tape n):ℕ:=(Finset.univ.filter (fun i=>(S.row i).hit x)).card
theorem Sheet.total_eq (S:Sheet I n) (x:Tape n):S.total x=4*(S.hits x:ℤ)-∑i,(S.row i).mass:=by
  classical
  simp only [total,Row.center,Finset.sum_sub_distrib]
  congr 1
  unfold Row.score hits
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul];ring

theorem Sheet.mean_lower (S:Sheet I n):(Fintype.card I:ℤ)≤∑i,(S.row i).mass:=by
  have h:∑i:I,(1:ℤ)≤∑i,(S.row i).mass:=Finset.sum_le_sum (fun i _=>by
    unfold Row.mass;split <;>norm_num)
  simpa using h

theorem Sheet.count_bound (S:Sheet I n) (x:Tape n) (cost:ℕ)
    (sq:S.total x^2≤64*(cost:ℤ)) (room:256*cost≤(Fintype.card I)^2):Fintype.card I≤8*S.hits x:=by
  have rr:256*(cost:ℤ)≤(Fintype.card I:ℤ)^2:=by exact_mod_cast room
  have v:=S.mean_lower
  have e:=S.total_eq x
  have non:0≤(Fintype.card I:ℤ):=Int.natCast_nonneg _
  have cmp:(Fintype.card I:ℤ)≤8*(S.hits x:ℤ):=by
    by_contra! lo
    have b:0< -(2*S.total x)-(Fintype.card I:ℤ):=by omega
    have c:0< -(2*S.total x)+(Fintype.card I:ℤ):=by omega
    nlinarith only [mul_pos b c,rr,sq]
  exact_mod_cast cmp

variable {m:ℕ} (sizes:Fin m→ℕ) (S:(j:Fin m)→Sheet (Fin (sizes j)) n)
theorem fixed_hits (j:Fin m) (room:256*(∑i,sizes i)≤(sizes j)^2):
    sizes j≤8*(S j).hits (assign sizes S):=by
  simpa only [Fintype.card_fin] using (S j).count_bound (assign sizes S) (∑i,sizes i)
    (each sizes S) (by simpa only [Fintype.card_fin] using room)

theorem small_ledger (M r:ℕ) (j:Fin m) (bound:∀i,sizes i≤M) (half:M≤(2*r)*sizes j)
    (room:1024*m*r^2≤M) (pr:0<r):256*(∑i,sizes i)≤(sizes j)^2:=by
  have sum_:∑i,sizes i≤m*M:=by
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (f:=sizes) (g:=fun _=>M) (fun i _=>bound i))
  have sq:=Nat.mul_self_le_mul_self half
  have t:=Nat.mul_le_mul_right M room
  have big:(4*r^2)*(256*(∑i,sizes i))≤(4*r^2)*(sizes j)^2:=by
    calc (4*r^2)*(256*(∑i,sizes i))≤(4*r^2)*(256*(m*M)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sum_)
         _=(1024*m*r^2)*M:=by ring
         _≤M*M:=t
         _≤((2*r)*sizes j)*((2*r)*sizes j):=sq
         _=_:=by ring
  exact Nat.le_of_mul_le_mul_left big (by positivity)
end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.fixed_hits
#print axioms Paper7.OrdinaryMenuMarkers.small_ledger
