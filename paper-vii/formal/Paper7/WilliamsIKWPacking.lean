import Paper7.WilliamsIKWProtocolInterface
import Mathlib.Algebra.Polynomial.Roots

/-! Several low-degree univariate restrictions cannot each match many of the
same bounded lists. The proof counts unions and controls every pairwise
intersection by the number of roots of a nonzero difference. -/
noncomputable section
namespace Paper7.WilliamsIKW.Recovery
open Finset Polynomial
open scoped BigOperators
theorem overlap {A X:Type} [DecidableEq A] [DecidableEq X] (s:Finset A) (rows:A→Finset X) (d:ℕ)
    (bound:∀a∈s,∀b∈s,a≠b→((rows a)∩(rows b)).card≤d):
    ∑a∈s,(rows a).card≤(s.biUnion rows).card+s.card^2*d:=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert a s fresh ih=>
    have old:=ih (fun i iin j jin ne=>bound i (mem_insert_of_mem iin) j (mem_insert_of_mem jin) ne)
    have each (j) (inside:j∈s):((rows a)∩(rows j)).card≤d:=
      bound a (mem_insert_self ..) j (mem_insert_of_mem inside) (by rintro rfl;exact fresh inside)
    have subset:(rows a∩s.biUnion rows)⊆s.biUnion (fun j=>rows a∩rows j):=by
      intro z hit;obtain ⟨az,rest⟩:=mem_inter.mp hit;obtain ⟨j,jin,jz⟩:=mem_biUnion.mp rest
      exact mem_biUnion.mpr ⟨j,jin,mem_inter.mpr ⟨az,jz⟩⟩
    have few:(rows a∩s.biUnion rows).card≤s.card*d:=calc
      _≤_:=Finset.card_le_card subset
      _≤_:=Finset.card_biUnion_le
      _≤∑_j∈s,d:=Finset.sum_le_sum each
      _=_:=by simp
    have both:=Finset.card_union_add_card_inter (rows a) (s.biUnion rows)
    rw [Finset.sum_insert fresh,Finset.biUnion_insert,Finset.card_insert_of_notMem fresh]
    nlinarith only [old,few,both,Nat.zero_le (s.card*d),Nat.zero_le d]
theorem agreement {F:Type} [Field F] [Fintype F] [DecidableEq F] (a b:_root_.Polynomial F) (ne:a≠b)
    (d:ℕ) (ha:a.natDegree≤d) (hb:b.natDegree≤d):((Finset.univ:Finset F).filter (fun x=>a.eval x=b.eval x)).card≤d:=by
  classical
  have sub_:a-b≠0:=sub_ne_zero.mpr ne
  have small:((Finset.univ:Finset F).filter (fun x=>a.eval x=b.eval x))⊆(a-b).roots.toFinset:=by
    intro x h;apply Multiset.mem_toFinset.mpr;apply (Polynomial.mem_roots sub_).mpr
    rw [Polynomial.IsRoot.def,Polynomial.eval_sub,sub_eq_zero];exact (Finset.mem_filter.mp h).2
  exact (Finset.card_le_card small).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    ((Polynomial.natDegree_sub_le _ _).trans (max_le ha hb))))
def matchesAt {F:Type} [Field F] [Fintype F] [DecidableEq F] (pred:F→Finset F) (a:_root_.Polynomial F):Finset (F×F):=
  ((Finset.univ:Finset F).filter (fun x=>a.eval x∈pred x)).image (fun x=>(x,a.eval x))
theorem matches_overlap {F:Type} [Field F] [Fintype F] [DecidableEq F] (pred:F→Finset F)
    (a b:_root_.Polynomial F) (ne:a≠b) (d:ℕ) (ha:a.natDegree≤d) (hb:b.natDegree≤d):
    ((matchesAt pred a)∩(matchesAt pred b)).card≤d:=by
  classical
  let proj:=fun x:F×F=>x.1
  let S:=matchesAt pred a∩matchesAt pred b
  have point (p: F×F) (hit:p∈S):p.2=a.eval p.1 ∧ p.2=b.eval p.1:=by
    obtain ⟨aa,bb⟩:=Finset.mem_inter.mp hit
    obtain ⟨x,_,eq_⟩:=Finset.mem_image.mp aa;obtain ⟨y,_,eq'⟩:=Finset.mem_image.mp bb
    exact ⟨eq_ ▸ rfl,eq' ▸ rfl⟩
  have inj:Set.InjOn proj (S:Finset _) :=by
    intro x hx y hy equal;apply Prod.ext equal
    exact (point x hx).1.trans ((congrArg a.eval equal).trans (point y hy).1.symm)
  have subset:S.image proj⊆(Finset.univ:Finset F).filter (fun x=>a.eval x=b.eval x):=by
    intro x h;obtain ⟨p,hit,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(point p hit).1.symm.trans (point p hit).2⟩
  exact (Finset.card_image_of_injOn inj).symm.le.trans ((Finset.card_le_card subset).trans (agreement a b ne d ha hb))
end Paper7.WilliamsIKW.Recovery
#print axioms Paper7.WilliamsIKW.Recovery.overlap
#print axioms Paper7.WilliamsIKW.Recovery.matches_overlap
