import ConcreteChronologicalGraph
import ChronologicalConcrete
import NativeOrderedSemantics

noncomputable section
namespace Paper7.DiagonalCompose.ChronologicalWire
open DefinitionalCNF CNFCloning PermissionDiagonalOrder
open Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open Paper7.DiagonalCompose.ChronologicalConcrete
open CNFPortNetwork
open SourceFormula

abbrev F (q : SignedThree) := concrete q

theorem countE (q : SignedThree) : ec q=2*total (F q) := by
  rw [(shapes q).2]
  unfold ec K
  omega
theorem countV (q : SignedThree) : vc q=K q+(F q).length := by
  rw [(shapes q).1]
  unfold vc K C
  omega
theorem countH (q : SignedThree) : hc q=1+total (F q) := by
  rw [(shapes q).2]
  rfl

def wire (q : SignedThree) : Fin (ec q) ≃ Position (F q) × Bool where
  toFun e :=
    ((numbering (F q)).symm ⟨e.val/2, by
      have h : e.val < 2*total (F q) := e.isLt.trans_eq (countE q)
      omega⟩,decide (e.val%2=1))
  invFun p := ⟨2*(numbering (F q) p.1).val+p.2.toNat,by
    have h := (numbering (F q) p.1).isLt
    have hb : p.2.toNat≤1 := by cases p.2 <;> decide
    rw [countE q]
    omega⟩
  left_inv e := by
    apply Fin.ext
    change 2*((numbering (F q)) ((numbering (F q)).symm _)).val+
      (decide (e.val%2=1)).toNat=e.val
    rw [Equiv.apply_symm_apply]
    have lo := Nat.mod_lt e.val (by decide : 0<2)
    have h := Nat.mod_add_div e.val 2
    by_cases b : e.val%2=1 <;> simp [b] <;> omega
  right_inv p := by
    have hh := (numbering (F q) p.1).isLt
    cases p with
    | mk a b =>
      apply Prod.ext
      · apply (numbering (F q)).injective
        change (numbering (F q) ((numbering (F q)).symm _))=_
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        change (2*(numbering (F q) a).val+b.toNat)/2=(numbering (F q) a).val
        cases b
        · change (2*(numbering (F q) a).val)/2=(numbering (F q) a).val
          omega
        · change (2*(numbering (F q) a).val+1)/2=(numbering (F q) a).val
          omega
      · change decide ((2*(numbering (F q) a).val+b.toNat)%2=1)=b
        cases b <;> simp

def left (q : SignedThree) : Fin (vc q) ≃ Nodes (F q) :=
  (finCongr (countV q)).trans finSumFinEquiv.symm

def unitFin : Fin 1 ≃ Unit where
  toFun _ := ()
  invFun _ := 0
  left_inv x := Subsingleton.elim _ x
  right_inv x := Subsingleton.elim _ x

def right (q : SignedThree) : Fin (hc q) ≃ Unit ⊕ Position (F q) :=
  (finCongr (countH q)).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr unitFin (numbering (F q)).symm))

theorem right_owner (q : SignedThree) (e : Fin (ec q)) :
    (Sum.inr (wire q e).1 : Unit ⊕ Position (F q))=right q (ycoord q e) := by
  have h : e.val<2*total (F q) := e.isLt.trans_eq (countE q)
  have small : e.val/2<total (F q) := by omega
  let i : Fin (total (F q)) := ⟨e.val/2,small⟩
  have same : finCongr (countH q) (ycoord q e) = finSumFinEquiv (.inr i : Fin 1 ⊕ Fin (total (F q))) := by
    apply Fin.ext
    change 1+e.val/2=_
    simp [finSumFinEquiv,i]
  change Sum.inr (wire q e).1 =
    (Equiv.sumCongr unitFin (numbering (F q)).symm)
      (finSumFinEquiv.symm (finCongr (countH q) (ycoord q e)))
  rw [same,Equiv.symm_apply_apply]
  rfl

#print axioms wire
#print axioms right_owner
end Paper7.DiagonalCompose.ChronologicalWire