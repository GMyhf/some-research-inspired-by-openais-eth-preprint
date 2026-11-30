import Paper7.WilliamsIKWPacking

/-! List recovery counts admissible pairs globally, then charges all
double-counting to roots of pairwise polynomial differences. -/
noncomputable section
namespace Paper7.WilliamsIKW.Recovery
open Finset
open scoped BigOperators
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]

def allowedPairs (P:F→Finset F):Finset (F×F):=Finset.univ.biUnion (fun x=>(P x).image (fun y=>(x,y)))
omit [Field F] in
theorem pair_budget (P:F→Finset F) (D:ℕ) (cap:∀x,(P x).card≤D):
    (allowedPairs P).card≤Fintype.card F*D:=calc
  _≤∑x:F,((P x).image (fun y=>(x,y))).card:=Finset.card_biUnion_le
  _≤∑_x:F,D:=Finset.sum_le_sum (fun x _=>(Finset.card_image_le).trans (cap x))
  _=_:=by simp
theorem match_budget (P:F→Finset F) (A:Finset (_root_.Polynomial F)) (D:ℕ) (cap:∀x,(P x).card≤D):
    (A.biUnion (matchesAt P)).card≤Fintype.card F*D:=by
  apply le_trans (Finset.card_le_card _) (pair_budget P D cap)
  intro z hz
  obtain ⟨a,_,h⟩:=Finset.mem_biUnion.mp hz
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h
  exact Finset.mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨_,(mem_filter.mp hx).2,rfl⟩⟩
theorem list_bound (P:F→Finset F) (A:Finset (_root_.Polynomial F)) (D d h L:ℕ)
    (cap:∀x,(P x).card≤D) (degree:∀a∈A,a.natDegree≤d)
    (enough:∀a∈A,h≤(matchesAt P a).card)
    (gap:Fintype.card F*D+L^2*d<L*h):A.card<L:=by
  classical
  by_contra! large
  obtain ⟨T,sub_,size⟩:=Finset.exists_subset_card_eq large
  have lower:L*h≤∑a∈T,(matchesAt P a).card:=calc
    _=∑_a∈T,h:=by simp [size]
    _≤_:=Finset.sum_le_sum (fun a ha=>enough a (sub_ ha))
  have upper:=overlap T (matchesAt P) d (fun a ha b hb ne=>matches_overlap P a b ne d
    (degree a (sub_ ha)) (degree b (sub_ hb)))
  rw [size] at upper
  exact (not_lt_of_ge (lower.trans (upper.trans (Nat.add_le_add_right (match_budget P T D cap) _)))) gap

theorem list_constants (N D d Q:ℕ) (hN:0<N)
    (room:8*N*(D+1)+2*(8*N*(D+1))^2*d ≤ Q):
    Q*D+(8*N*(D+1))^2*d < (8*N*(D+1))*(Q/(2*N)):=by
  have denom:0<2*N:=by omega
  have rem:=Nat.mod_lt Q denom
  have divide:=Nat.mod_add_div Q (2*N)
  let T:=Q/(2*N)
  have eq_:Q=Q%(2*N)+(2*N)*T:=divide.symm
  have pos:0<Q:=by nlinarith [Nat.le_add_left (8*N*(D+1)) (2*(8*N*(D+1))^2*d)]
  have small: 4*(D+1)*(Q%(2*N)) < 8*N*(D+1):=by nlinarith [Nat.mul_lt_mul_of_pos_left rem (show 0<4*(D+1) by omega)]
  change Q*D+(8*N*(D+1))^2*d < 8*N*(D+1)*T
  nlinarith only [room,pos,small,congrArg (fun v=>4*(D+1)*v) eq_,Nat.zero_le (Q*D)]
end Paper7.WilliamsIKW.Recovery
#print axioms Paper7.WilliamsIKW.Recovery.list_bound
#print axioms Paper7.WilliamsIKW.Recovery.list_constants
