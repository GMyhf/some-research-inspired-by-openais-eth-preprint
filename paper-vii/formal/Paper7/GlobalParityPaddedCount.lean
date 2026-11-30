import Paper7.GlobalParityPaddingGraph
import Paper7.GlobalParityCountedGraphFile
import Paper7.GlobalParityPermissionAddress

/-! The actual power-padded loopless graph and its original permission
template have exactly the source count. The true predetermined positive
child at zero probe uses the exact printed multiplicity q². -/
noncomputable section
namespace Paper7.GlobalParityPaddedCount
open GlobalParityPaddingGraph GlobalParitySubdivideTour GlobalParityPrintedPadding
open GlobalParityHamiltonianHard GlobalParityHamiltonianPermission GlobalParityHamiltonianSource
open Equiv DefinitionalCNF PermanentEncoding HCSwitch OrdinaryPermissions HCPermissions
open scoped Classical
def renamed {A B:Type} (e:A≃B) (G:A→A→Bool) (H:B→B→Bool) (edges:∀x y,G x y=H (e x) (e y)):Tours G≃Tours H:=by
  apply Equiv.subtypeEquiv e.permCongr
  intro f;constructor
  · rintro ⟨live,ok⟩;refine ⟨GlobalParitySortedCycle.relabel e f live,?_⟩
    intro v;obtain ⟨x,rfl⟩:=e.surjective v
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply,←edges];exact ok x
  · rintro ⟨live,ok⟩
    have back:=GlobalParitySortedCycle.relabel e.symm (e.permCongr f) live
    rw [←Equiv.permCongr_symm,Equiv.symm_apply_apply] at back
    refine ⟨back,?_⟩;intro x;have h:=ok (e x);rw [Equiv.permCongr_apply,Equiv.symm_apply_apply,←edges] at h;exact h
def expansion (G:ℕ→ℕ→Bool) (d:ℕ) (pos:0<d) (k:ℕ):Tours (fun i j:Fin d=>G i.val j.val)≃Tours (matrix d k G):=by
  induction k with
  | zero=>exact renamed (Equiv.refl _) _ _ (fun x y=>(initial G x y).symm)
  | succ k ih=>
    let a:Fin (d+k):=⟨0,by omega⟩
    exact (ih.trans (GlobalParitySubdivideTour.lift (matrix d k G) a)).trans
      (renamed (label d k) _ _ (one G pos)).symm
def total {d:ℕ} (G:Fin d→Fin d→Bool) (i j:ℕ):Bool:=if h:i<d ∧ j<d then G ⟨i,h.1⟩ ⟨j,h.2⟩ else false
def N (d:ℕ):=d+extra d
def result {d:ℕ} (G:Fin d→Fin d→Bool):=matrix d (extra d) (total G)
theorem original_K (d:ℕ):PhysicalCells.printedK (N d)=(q d)^2:=by rw [N,(parameters d).2.2.2,GlobalParityPrintedPadding.original]
def tours {d:ℕ} (G:Fin d→Fin d→Bool) (pos:0<d):Supported G≃Supported (result G):=by
  let e:=renamed (Equiv.refl _) G (fun i j:Fin d=>total G i.val j.val) (fun i j=>by simp [total,i.isLt,j.isLt])
  exact e.trans (expansion (total G) d pos _)
theorem diag {d:ℕ} (G:Fin d→Fin d→Bool) (pos:0<d) (zero:∀v,G v v=false) (i:Fin (N d)):(result G) i i=false:=by
  unfold result GlobalParityPaddingGraph.matrix bit
  by_cases h:i.val<d
  · rw [if_pos h];by_cases z:i.val=0
    · rw [if_pos z];have hh:total G i.val 0=false:=by
        rw [←z];simp [total,h,zero]
      simp [hh]
    · simp [z,h,total,zero]
  · rw [if_neg h];apply decide_eq_false;omega
theorem fixed {d:ℕ} (G:Fin d→Fin d→Bool) (pos:0<d) (zero:∀v,G v v=false):
    let D:=N d;let P:=loopless D;let r:Fin D:=⟨0,by dsimp [D,N];omega⟩
    let K:=PhysicalCells.printedK D;let copy:Fin K:=⟨0,PrintedWidths.positive_copies D⟩
    Nat.card (model (immutable P r (bits (fun _=>true) (fun e j=>if j=copy then gate (result G) e else true))))=Nat.card (Supported G):=by
  let D:=N d;let P:=loopless D;let r:Fin D:=⟨0,by dsimp [D,N];omega⟩
  let copy:Fin (PhysicalCells.printedK D):=⟨0,PrintedWidths.positive_copies D⟩
  have effect:=full_cube P r (fun _=>copy) (gate (result G))
  change Nat.card (model (immutable P r _))=_
  rw [Nat.card_eq_fintype_card,effect,←Nat.card_eq_fintype_card]
  exact Nat.card_congr ((filtered (result G) (diag G pos zero)).trans (tours G pos).symm)
#print axioms expansion
#print axioms fixed
end Paper7.GlobalParityPaddedCount
end
