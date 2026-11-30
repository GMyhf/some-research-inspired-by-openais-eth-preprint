import Paper7.MainUniformLeafRate
import Paper7.MainUniformCloneIncidence

/-! Compare arbitrary-algebra literal markers on assignments, including
false markers and declared names unused by the signed formula. -/
noncomputable section
namespace Paper7.MainUniform
open ScheduledLeaf CloneIncidence MainGroups MarkedIncidence
open scoped BigOperators
def Satisfies {n f h:ℕ} (v:Fin h→Fin n) (a:Fin h→Fin f) (sg:Fin h→Bool) (x:Fin n→Bool):Prop:=
  ∀j:Fin f,∃i:Fin h,a i=j ∧ x (v i)=sg i
instance {n f h:ℕ} (v:Fin h→Fin n) (a:Fin h→Fin f) (sg:Fin h→Bool) (x:Fin n→Bool):Decidable (Satisfies v a sg x):=
  Fintype.decidableForallFintype
def literalMark {S:Type} [One S] {m:ℕ} (pin:Option (Fin m)) (w:ℕ→S):S:=pin.elim 1 (fun i=>w i.val)
def markedSum {S:Type} [CommSemiring S] {n f h m:ℕ} (v:Fin h→Fin n) (a:Fin h→Fin f) (sg:Fin h→Bool)
    (pin:Fin n→Bool→Option (Fin m)) (w:ℕ→S):S:=
  ∑x:{x:Fin n→Bool//Satisfies v a sg x},∏j,literalMark (pin j (x.val j)) w

theorem ScheduledLeaf.Large.value {S:Type} [CommRing S] [Algebra ℚ S] (p:Large) (w:ℕ→S):
    p.leaf.count w=markedSum p.var p.fac p.sign p.pin w:=by
  classical
  let z:=fun x:Fin p.V→Bool=>∏v,literalMark (p.pin v (x v)) w
  let g:=fun x:Fin p.V→Bool=>if Satisfies p.var p.fac p.sign x then z x else 0
  have eq_ (A:Finset (Fin p.V)):p.leaf.holds A↔Satisfies p.var p.fac p.sign (MainCNF.assignment A):=by
    constructor
    · intro h f;obtain ⟨i,hi⟩:=h f;exact ⟨i.val,i.property,hi⟩
    · intro h f;obtain ⟨i,hi,lit⟩:=h f;exact ⟨⟨i,hi⟩,lit⟩
  calc
    _=∑A:Finset (Fin p.V),g (MainCNF.assignments A):=by
      apply Finset.sum_congr rfl;intro A _
      change (if p.leaf.holds A then _ else _)=if Satisfies p.var p.fac p.sign (MainCNF.assignment A) then _ else _
      by_cases yes:p.leaf.holds A
      · rw [if_pos yes,if_pos ((eq_ A).mp yes)];rfl
      · rw [if_neg yes,if_neg (fun h=>yes ((eq_ A).mpr h))]
    _=∑x,g x:=MainCNF.assignments.sum_comp g
    _=markedSum p.var p.fac p.sign p.pin w:=by
      change (∑x,if Satisfies p.var p.fac p.sign x then z x else 0)=_
      rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ];rfl
end Paper7.MainUniform
#print axioms Paper7.MainUniform.ScheduledLeaf.Large.value
