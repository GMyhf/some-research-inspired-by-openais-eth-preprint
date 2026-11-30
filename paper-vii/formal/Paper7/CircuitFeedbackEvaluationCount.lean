import Paper7.CircuitFeedbackEvaluationTrace

namespace Paper7.CircuitBlocks.Feedback.Evaluation
open SharedCircuit TruthCNF Boundary Boundary.Source Boundary.BlockEntry Placed
open scoped BigOperators
variable (p:Graph w g) (X:Cut w g)
noncomputable def privateEnum (b:Option (Signal w g)):Fin (2^dimension p X b)≃((splitGraph p X).Priv b→Bool):=
  (digitOrder _).trans (Equiv.arrowCongr (inputOrder p X b).symm (.refl _))
noncomputable def boundaryEnum:Fin (2^visible X)≃((splitGraph p X).Port→Bool):=
  (digitOrder _).trans (Equiv.arrowCongr (portOrder p X).symm (.refl _))
theorem privateEnum_apply (b:Option (Signal w g)) (i:Fin (2^dimension p X b)):
    privateEnum p X b i=chosen p X b i.val:=funext (fun q=>(input_digit p X b i.val q).symm)
theorem boundaryEnum_apply (i:Fin (2^visible X)):boundaryEnum p X i=assigned p X i.val:=
  funext (fun q=>(port_digit p X i.val q).symm)

def vote (o:Fin g) (b:Option (Signal w g)) (a r:ℕ):Bool:=decide (r<2^dimension p X b) && pass p X b a r o
def tally (o:Fin g) (b:Option (Signal w g)) (a r:ℕ):ℕ:=∑i∈Finset.range r,(vote p X o b a i).toNat
theorem step (o:Fin g) (b:Option (Signal w g)) (a r:ℕ):
    tally p X o b a (r+1)=tally p X o b a r+(vote p X o b a r).toNat:=Finset.sum_range_succ _ _
theorem tally_bound (o:Fin g) (b:Option (Signal w g)) (a r:ℕ):tally p X o b a r≤r:=by
  induction r with
  | zero=>simp [tally]
  | succ r ih=>rw [step];exact Nat.add_le_add ih (Bool.toNat_le _)

theorem true_count (o:Fin g) (b:Option (Signal w g)) (a H:ℕ) (fit:dimension p X b≤H):
    tally p X o b a (2^H)=(splitGraph p X).entry p o (assigned p X a) b:=by
  classical
  let D:=dimension p X b;let V:=fun r=>vote p X o b a r;let F:=fun r=>(V r).toNat
  let P:=splitGraph p X;let patch_:=fun r:P.Priv b→Bool=>P.Patch p o (assigned p X a) b r
  have size:2^D≤2^H:=Nat.pow_le_pow_right (by decide) fit
  have full_:(∑r∈Finset.range (2^D),F r)=∑r∈Finset.range (2^H),F r:=Finset.sum_subset (Finset.range_mono size) (by
    intro r _ outside;have gap:¬r<2^dimension p X b:=fun h=>outside (Finset.mem_range.mpr h);simp [F,V,vote,gap])
  change (∑r∈Finset.range (2^H),F r)=_;rw [←full_,←Fin.sum_univ_eq_sum_range F]
  have row (i:Fin (2^D)):F i.val=if patch_ (privateEnum p X b i) then 1 else 0:=by
    have ok:pass p X b a i.val o=true↔patch_ (privateEnum p X b i):=by rw [privateEnum_apply];exact valid .. 
    have small:i.val<2^dimension p X b:=i.isLt
    by_cases yes:patch_ (privateEnum p X b i)
    · simp [F,V,vote,small,ok.mpr yes,yes]
    · have no_:=Bool.eq_false_iff.mpr (fun hit=>yes (ok.mp hit));simp [F,V,vote,small,no_,yes]
  simp_rw [row]
  rw [(privateEnum p X b).sum_comp (fun x=>if patch_ x then (1:ℕ) else 0),←Finset.card_filter]
  rw [Placement.entry,Nat.card_eq_fintype_card,Fintype.card_subtype]

def product (o:Fin g) (a H:ℕ):ℕ:=∏b:Option (Signal w g),tally p X o b a (2^H)
def branch (o:Fin g) (a H:ℕ):ℕ:=if a<2^visible X then product p X o a H else 0
def total (o:Fin g) (A H:ℕ):ℕ:=∑a∈Finset.range A,branch p X o a H

theorem counted (o:Fin g) (K H:ℕ) (cut:visible X≤K) (locals:∀b,dimension p X b≤H):
    total p X o (2^K) H=Nat.card {x:Fin w→Bool//p.run (Gate.value x) o=true}:=by
  classical
  let V:=visible X;let B:=fun a=>branch p X o a H;let P:=splitGraph p X
  have bound:2^V≤2^K:=Nat.pow_le_pow_right (by decide) cut
  have full_:(∑a∈Finset.range (2^V),B a)=∑a∈Finset.range (2^K),B a:=Finset.sum_subset (Finset.range_mono bound)
    (by intro a _ outside;exact if_neg (fun h=>outside (Finset.mem_range.mpr h)))
  change (∑a∈Finset.range (2^K),B a)=_;rw [←full_,←Fin.sum_univ_eq_sum_range B]
  have term (i:Fin (2^V)):B i.val=∏b,P.entry p o (boundaryEnum p X i) b:=by
    change (if i.val<2^V then _ else 0)=_;rw [if_pos i.isLt,boundaryEnum_apply]
    exact Finset.prod_congr rfl (fun b _=>true_count p X o b i.val H (locals b))
  simp_rw [term];rw [(boundaryEnum p X).sum_comp (fun a=>∏b,P.entry p o a b)]
  exact branch_count p o X

end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.true_count
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.counted

