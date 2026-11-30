import Paper7.OrdinaryMenuRegularInversions
import Paper7.DegreeThreePlaneRealizationColumns
import Paper7.DegreeThreeRegularFile

/-! The actual cubic matrix order changes by eighty vertices per forced positive exact-one row. The count uses the original polygonal-layout crossing schedule. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.RegularRows
open DegreeThreeHamiltonian DegreeThreeHamiltonian.PlaneCross DegreeThreeHamiltonian.PlaneDrawing
open scoped BigOperators Classical

private theorem ordered_key {rad lo hi early late : ℕ} (hpos : early < late) (fits : late < rad) :
    rad * lo + early < rad * hi + late ↔ lo ≤ hi := by
  constructor
  · intro h;by_contra! larger
    have many:=Nat.mul_le_mul_left rad (show hi+1 ≤ lo from larger)
    rw [Nat.mul_add,Nat.mul_one] at many;omega
  · intro h;have many:=Nat.mul_le_mul_left rad h;omega

private def index (p:Compiler.Input):Position p.m≃Address.A p:=finProdFinEquiv
private theorem index_value (p:Compiler.Input) (v:Position p.m):(index p v).val=address v:=by
  change v.2.val+3*v.1.val=3*v.1.val+v.2.val;omega
private theorem owner_index (p:Compiler.Input) (v:Position p.m):Compiler.owner p (index p v)=p.T.owner v.1 v.2:=by
  change p.T.owner ((index p).symm (index p v)).1 ((index p).symm (index p v)).2=_
  rw [Equiv.symm_apply_apply]
private theorem native (p:Compiler.Input) (v w:Position p.m):
    (index p v)∈Address.cross p (index p w) ↔ Crosses p.T (v,w):=by
  simp only [Address.cross,Finset.mem_filter,Finset.mem_univ,true_and,Address.cuts,Address.key,owner_index]
  change (_ ∧ (index p v).val<(index p w).val) ↔ (_ ∧ _)
  by_cases before:(index p v).val<(index p w).val
  · rw [ordered_key before (index p w).isLt,index_value,index_value]
    exact and_comm
  · have h:¬address v<address w:=by simpa only [index_value] using before
    simp only [before,h,and_false,false_and]

private theorem paired_ext {A B:Type} (P:A→B→Prop) (x y:Σa,{b:B//P a b})
    (left:x.1=y.1) (right:x.2.val=y.2.val):x=y:=by
  rcases x with ⟨a,⟨b,h⟩⟩;rcases y with ⟨c,⟨d,k⟩⟩
  dsimp only at left right;cases left;cases right;rfl

private def named (p:Compiler.Input):(Σi:Address.A p, ↑(Address.cross p i))≃Crossed p.T where
  toFun z:=⟨((index p).symm z.2.val,(index p).symm z.1),(native p _ _).mp (by simpa only [Equiv.apply_symm_apply] using z.2.property)⟩
  invFun z:=⟨index p z.val.2,⟨index p z.val.1,(native p _ _).mpr z.property⟩⟩
  left_inv z:=paired_ext (fun i j=>j∈Address.cross p i) _ _ ((index p).apply_symm_apply z.1) ((index p).apply_symm_apply z.2.val)
  right_inv:=by rintro ⟨⟨v,w⟩,h⟩;simp

private theorem width_sum (p:Compiler.Input) (t:ℕ) (le:t≤Compiler.count p):
    Realization.width p t=∑i∈Address.active p t (fun _=>True),Address.C p i:=by
  induction t with
  | zero=>simp [Realization.width_zero,Address.active_zero]
  | succ t ih=>
    let a:Address.A p:=⟨t,le⟩
    have absent:Address.order p a∉Address.active p t (fun _=>True):=by simp [a]
    rw [Realization.width_succ a,Address.coord_count,ih (Nat.le_of_succ_le le),Address.active_succ a,if_pos trivial,Finset.sum_insert absent]
    exact Nat.add_comm _ _

theorem original_crossings (p:Compiler.Input):
    Schedule.inversionCount Occurrence.target (Occurrence.route p.T)=Nat.card (Crossed p.T):=by
  have eq:=width_sum p (Compiler.count p) le_rfl
  have full:Address.active p (Compiler.count p) (fun _=>True)=Finset.univ:=by
    ext i;simp [Address.mem_active,(Address.rank p i).isLt]
  rw [Realization.width,Address.labels_end,full] at eq
  rw [eq,←Nat.card_congr (named p),Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply Finset.sum_congr rfl;intro i _
  exact (Fintype.card_coe (Address.cross p i)).symm

theorem physical_order (p:Compiler.Input):(Regular.Matrix.output p).n=
    2*p.n+36*p.m+4+40*Nat.card (Crossed p.T):=by
  have h:=Fintype.card_congr (Numeric.crossed p.T).vertices
  rw [Fintype.card_fin,Occurrence.size,original_crossings] at h
  change (Numeric.crossed p.T).code.n+1=_;omega

def augmented (p:Compiler.Input) (q:ℕ):Compiler.Input:=⟨p.n+2*q,p.m+q,pad p.T q⟩

theorem increased (p:Compiler.Input) (q:ℕ):
    (Regular.Matrix.output (augmented p q)).n=(Regular.Matrix.output p).n+80*q:=by
  rw [physical_order,physical_order];change 2*(p.n+2*q)+36*(p.m+q)+4+40*Nat.card (Crossed (pad p.T q))=_
  rw [count_crossings];omega
#print axioms original_crossings
#print axioms increased
end Paper7.OrdinaryMenuDiagonal.RegularRows
