import Paper7.NormalBarrierOwnerCut
import Paper7.NormalBarrierSupportRank
import Paper7.NormalBarrierSwitchFamily

/-! Transport the graph support and switch inequalities to actual
two-ended variable-alphabet physical networks. Their full scalar is
computed by summing every internal edge assignment. -/

noncomputable section
namespace Paper7.NormalBarrier.OwnerCut
open scoped BigOperators
open DNNF Crossing AlgebraCapacity
variable {E V I:Type} [Fintype E] [Fintype V] [Fintype I] [DecidableEq E] [DecidableEq V] [DecidableEq I]
variable (G:Geometry E V I) (c:V→Bool) (Q:E→Type*) [∀e,Fintype (Q e)]

def width := Fintype.card (Piece (G.tag c) Q .cut)
def label := (Fintype.equivFin (Piece (G.tag c) Q .cut)).symm

theorem physical_sum {R:Type*} [CommSemiring R] (F:Table G Q R) (x:I→Bool) :
    ∑j:Fin (width G c Q),westSum G c Q F (fun v => x v.val) (label G c Q j) *
      eastSum G c Q F (fun v => x v.val) (label G c Q j)=contract G Q F x := by
  exact (Equiv.sum_comp (label G c Q) (fun C => westSum G c Q F (fun v => x v.val) C *
    eastSum G c Q F (fun v => x v.val) C)).trans (factorization G c Q F x).symm

def support {R:Type*} [CommRing R] (H:Graph I) (F:Table G Q R) (ok:∀u,contract G Q F u≠0↔H.pos u) :
    SupportRep H (originals G c) R (width G c Q) where
  rows x j := westSum G c Q F x (label G c Q j)
  columns j y := eastSum G c Q F y (label G c Q j)
  correct u := by rw [cutValue,physical_sum]; exact ok u

theorem field_bonds {K:Type*} [Field K] (H:Graph I) (F:Table G Q K) (ok:∀u,contract G Q F u≠0↔H.pos u)
    (M:Matching H (originals G c)) : 2^M.edges.card≤∏e:{e:E // G.tag c e=.cut},Fintype.card (Q e.val) := by
  exact (field_rank (support G c Q H F ok) M).trans_eq (states G c Q)

theorem finite_bonds {R:Type*} [CommRing R] [Fintype R] (H:Graph I) (F:Table G Q R)
    (ok:∀u,contract G Q F u≠0↔H.pos u) (M:Matching H (originals G c)) :
    2^(2^M.edges.card)≤Fintype.card R^(∏e:{e:E // G.tag c e=.cut},Fintype.card (Q e.val)) := by
  rw [←states G c Q]; exact finite_rank (support G c Q H F ok) M

theorem jet_bonds {D K:Type*} [CommRing D] [Field K] {p ell:ℕ} (word:CoefficientWord D K p)
    (pos:0<ell) (H:Graph I) (F:Table G Q (Jet D ell)) (ok:∀u,contract G Q F u≠0↔H.pos u)
    (M:Matching H (originals G c)) :
    M.edges.card.choose (M.edges.card/2)≤(∏e:{e:E // G.tag c e=.cut},Fintype.card (Q e.val))*min p ell := by
  rw [←states G c Q]; exact jet_middle word pos (support G c Q H F ok) M _

section Parity
variable {J:Type} [Fintype J] [LinearOrder J] (N:Geometry E V J)

def parity (H:Graph J) (F:Table N Q ℝ) (D:ℝ→Bool) (ok:∀u,D (contract N Q F u)=decide (quadratic H u≠0)) :
    ParityRep H (originals N c) (width N c Q) where
  rows x j := westSum N c Q F x (label N c Q j)
  columns y j := eastSum N c Q F y (label N c Q j)
  decode := D
  correct u := by rw [physical_sum]; exact ok u

theorem switch_bonds (H:Graph J) (F:Table N Q ℝ) (D:ℝ→Bool) (ok:∀u,D (contract N Q F u)=decide (quadratic H u≠0))
    (M:Matching H (originals N c)) :
    let d := ReadoutSwitches.switches D ((parity c Q N H F D ok).outputs M)
    2^M.edges.card≤(((∏e:{e:E // N.tag c e=.cut},Fintype.card (Q e.val))+d).choose d)^2 := by
  rw [←states N c Q]
  exact ParityRep.switch_bound (parity c Q N H F D ok) M

end Parity
end Paper7.NormalBarrier.OwnerCut

#print axioms Paper7.NormalBarrier.OwnerCut.field_bonds
#print axioms Paper7.NormalBarrier.OwnerCut.switch_bonds
