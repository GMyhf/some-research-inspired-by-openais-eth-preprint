import Paper7.NativeMersenneRootGeometry
import Paper7.NativeMersenneAggregateOrder

/-! A common physical root, its original finite precision, every
different histogram tuple, and the value of their joint evaluation. -/
namespace Paper7.NativeMersenne
open NativeCauchy FinitePrecision NativePackets
open scoped BigOperators

def evenBank (P j a:ℕ) (_p:Fin P) (i:Fin (2^j-1)):Word (a+1):=rowAnchor a i.val
def oddBank (P a:ℕ) (_p:Fin P) (i:Fin (2^a/2)):Word (a+1):=otherColumn a i.val

theorem original_root (P j a w:ℕ) (active:0<a) (mesh:2*(2^j-1)≤2^a)
    (large:a+2≤2^j-1) (clock:3*P*(2^j-1)^2<w):
    let k:ℕ:=2^j-1;let t:=rootPoint a;let atRow:=evenBank P j a;let other:=oddBank P a
    (NativeCauchy.node (origin a) t=1 ∧ ModeLabels.Active 0 t) ∧
    (∀β:Fin P→AddressOf (Fin (2*k)) k,tableValue (Word w) j (origin a) t atRow other β≠0) ∧
    (Fintype.card (Fin P→AddressOf (Fin (2*k)) k)=((3*k-1).choose k)^P ∧
      2^(P*k)≤Fintype.card (Fin P→AddressOf (Fin (2*k)) k) ∧ Fintype.card (Fin P→AddressOf (Fin (2*k)) k)≤2^(P*(3*k-1))) ∧
    (∑β:Fin P→AddressOf (Fin (2*k)) k,tableValue (Word w) j (origin a) t atRow other β)=
      total (Word w) j (origin a) t atRow other ∧
    (∑β:Fin P→AddressOf (Fin (2*k)) k,tableValue (Word w) j (origin a) t atRow other β)≠0:=by
  let k:ℕ:=2^j-1
  have cross_ (p:Fin P) (i:Fin k):Odd (gap (rootPoint a) (evenBank P j a p i)):=by
    exact ⟨i.val,even_row a i.val active (by have h:=i.isLt;dsimp only [k] at h;omega)⟩
  have pos:0<k:=by dsimp [k];omega
  refine ⟨actual_chart a active,fun β=>whole_word j (origin a) (rootPoint a) _ _ β cross_ large clock,table_count P k pos,same_subtable ..,?_⟩
  apply sum_survives _ _ _ _ _ cross_ pos
  change 3*P*k^2<w at clock;change a+2≤k at large;change P*k*(a+1)<w
  have bound:=Nat.mul_le_mul_left (P*k) (show a+1≤k by omega);nlinarith

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.original_root
