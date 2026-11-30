import Paper7.BackdoorPhysicalSource
import Paper7.BackdoorPhysicalLeafPolynomial

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafSource
open Explicit.Scan CircuitBlocks.Boundary CircuitLanguages.Relativized

def members (S:Support n):{i:Fin n//memAt S i.val=true}≃↥S where
  toFun i:=⟨i.val,by have x:=i.property;rwa [mem_at,decide_eq_true_eq] at x⟩
  invFun i:=⟨i.val,by rw [mem_at,decide_eq_true_eq];exact i.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem size (S:Support n):CompactRank.count (memAt S) n=S.card:=by
  have bij:=(Ordinal.numbering (memAt S) n).symm.trans (members S)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_congr bij

noncomputable def inverse (S:Support n) (i:Fin S.card):Fin n:=
  ((Ordinal.numbering (memAt S) n).symm ⟨i.val,i.isLt.trans_eq (size S).symm⟩).val

theorem inverse_member (S:Support n) (i:Fin S.card):inverse S i∈S:=by
  let e:Fin (CompactRank.count (memAt S) n):=⟨i.val,i.isLt.trans_eq (size S).symm⟩
  exact ((members S) ((Ordinal.numbering (memAt S) n).symm e)).property

theorem inverse_count (S:Support n) (i:Fin S.card):CompactRank.count (memAt S) (inverse S i).val=i.val:=by
  let e:Fin (CompactRank.count (memAt S) n):=⟨i.val,i.isLt.trans_eq (size S).symm⟩
  exact congrArg Fin.val ((Ordinal.numbering (memAt S) n).apply_symm_apply e)

theorem ordered_inverse (S:Support n):inverse S=S.orderEmbOfFin rfl:=by
  apply Finset.orderEmbOfFin_unique rfl (inverse_member S)
  intro i j lt;by_contra! reversed
  have counts:=Ordinal.monotone (memAt S) (show (inverse S j).val≤(inverse S i).val from reversed)
  rw [inverse_count,inverse_count] at counts;exact not_le_of_gt lt counts

theorem original_rank (S:Support n) (i:Fin n) (in_:i∈S):
    CompactRank.count (memAt S) i.val=((S.orderIsoOfFin rfl).symm ⟨i,in_⟩).val:=by
  let j:Fin S.card:=(S.orderIsoOfFin rfl).symm ⟨i,in_⟩
  have id_:inverse S j=i:=(congrFun (ordered_inverse S) j).trans (congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i,in_⟩))
  exact (congrArg (fun x:Fin n=>CompactRank.count (memAt S) x.val) id_.symm).trans (inverse_count S j)

end Paper7.QuadraticVerifier.BackdoorCount.LeafSource
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.original_rank
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.ordered_inverse
