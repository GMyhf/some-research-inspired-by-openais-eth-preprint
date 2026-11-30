import Paper7.NativeDfsStoredPacketPins
import Paper7.DenseChildFibres

/-! Each measured old incidence contributes once to exactly its stored
packet. On a live flag the expanded word gives precisely the native
numbered half-edge assignment on that side. -/
noncomputable section
namespace Paper7.DenseChild
open NativeDfsNetwork NativeDfsNetwork.PacketPorts NativeDfsNetwork.Scan NativePhysicalSlots.Packing
open scoped BigOperators

variable {R:Type} [CommRing R]
def oldUnary (r:Request) (l h:Fin r.E→Bool→R) (j:Fin (edges r.x r.y r.d r.g)) (b:Bool):R:=
  Sum.elim (fun i=>l i.val b) (fun i=>h i.val b) ((halfNumber r.x r.y r.rows_ r.cols_ r.g).symm j)
def blackPort (r:Request) (l:Fin r.E→Bool→R) (j:Fin r.E):=
  if present false r.x r.y r.d r.g r.p j then l j (r.Y j) else 1
def whitePort (r:Request) (h:Fin r.E→Bool→R) (j:Fin r.E):=
  if present true r.x r.y r.d r.g r.p j then h j (r.X j) else 1

theorem retained {A:Type} [Fintype A] (P:A→Prop) [DecidablePred P] (u:A→R) (out:∀i,¬P i→u i=1) :
    (∏j,u j)=∏i:{j//P j},u i.val := by
  rw [←Fintype.prod_subtype_mul_prod_subtype P u]
  have h:∀i:{j//¬P j},u i.val=1:=fun i=>out _ i.property
  simp only [h,Finset.prod_const_one,mul_one]

theorem group_product (r:Request) (l h:Fin r.E→Bool→R):
    (∏j,blackPort r l j)*(∏j,whitePort r h j)=
      ∏j,if owner r.x r.y r.d r.g j=r.p then oldUnary r l h j (r.σ j) else 1 := by
  let L:=fun i=>r.rows_ (r.x i)=r.g
  let H:=fun i=>r.cols_ (r.y i)=r.g
  let e:=halfNumber r.x r.y r.rows_ r.cols_ r.g
  let inside:=fun j=>if owner r.x r.y r.d r.g j=r.p then oldUnary r l h j (r.σ j) else 1
  have skipL (j) (miss:¬L j) : blackPort r l j=1:=by
    have miss':¬((r.loc j).1=r.p ∧ r.rows_ (r.x j)=r.g):=fun x=>miss x.2
    simp only [blackPort,present,decide_eq_true_eq]
    exact if_neg miss'
  have skipH (j) (miss:¬H j) : whitePort r h j=1:=by
    have miss':¬((r.loc j).1=r.p ∧ r.cols_ (r.y j)=r.g):=fun x=>miss x.2
    simp only [whitePort,present,decide_eq_true_eq]
    exact if_neg miss'
  change _=∏j,inside j
  rw [retained L _ skipL,retained H _ skipH,←e.prod_comp inside,Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl;intro i _
    change _=if (r.loc (halfEdge (e.symm (e (.inl i))))).1=r.p then _ else 1
    rw [Equiv.symm_apply_apply]
    have hi:r.rows_ (r.x i.val)=r.g:=i.property
    have member : group_ false r.x r.y r.d i.val=r.g:=hi
    simp only [halfEdge,Sum.elim_inl,blackPort,present,decide_eq_true_eq,member,and_true,oldUnary]
    by_cases pk:(r.loc i.val).1=r.p
    · simp only [if_pos pk,show (halfNumber r.x r.y r.rows_ r.cols_ r.g).symm (e (.inl i))=.inl i from e.symm_apply_apply _,Sum.elim_inl]
      exact congrArg (l i.val) (row_selected r i.val pk hi)
    · simp [pk]
  · apply Finset.prod_congr rfl;intro i _
    change _=if (r.loc (halfEdge (e.symm (e (.inr i))))).1=r.p then _ else 1
    rw [Equiv.symm_apply_apply]
    have hi:r.cols_ (r.y i.val)=r.g:=i.property
    have member : group_ true r.x r.y r.d i.val=r.g:=hi
    simp only [halfEdge,Sum.elim_inr,whitePort,present,decide_eq_true_eq,member,and_true,oldUnary]
    by_cases pk:(r.loc i.val).1=r.p
    · simp only [if_pos pk,show (halfNumber r.x r.y r.rows_ r.cols_ r.g).symm (e (.inr i))=.inr i from e.symm_apply_apply _,Sum.elim_inr]
      exact congrArg (h i.val) (col_selected r i.val pk hi)
    · simp [pk]

theorem compact_product (r:Request) (l h:Fin r.E→Bool→R) :
    (∏j,blackPort r l j)*(∏j,whitePort r h j)=
    ∏i,oldUnary r l h (position (owner r.x r.y r.d r.g) r.p i).val (r.σ (position (owner r.x r.y r.d r.g) r.p i).val) := by
  rw [group_product]
  let own_:=owner r.x r.y r.d r.g
  let f:=fun j=>oldUnary r l h j (r.σ j)
  have split:=retained (fun j=>own_ j=r.p) (fun j=>if own_ j=r.p then f j else 1) (fun j no=>if_neg no)
  change (∏j,if own_ j=r.p then f j else 1)=_
  rw [split]
  apply Eq.trans _ ((position own_ r.p).prod_comp (fun i=>f i.val)).symm
  apply Finset.prod_congr rfl
  intro i _
  exact if_pos i.property

end Paper7.DenseChild
#print axioms Paper7.DenseChild.compact_product
