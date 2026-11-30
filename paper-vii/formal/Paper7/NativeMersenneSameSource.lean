import Paper7.NativeMersenneSourceTable

/-! One finite table, one original matching network, one probe and one
precision, including the complete weak-composition count and its sum. -/
noncomputable section
namespace Paper7.NativeMersenne.Scale
open FinitePrecision NativeCauchy NativePackets ModeLabels SelectedRows
open scoped BigOperators

def tableType (s:ℕ):Fintype (typedTable s):=inferInstanceAs (Fintype (Picked (symbols s)→_))
attribute [local instance] tableType

theorem original_table (s p:ℕ):
    let j:=j s;let a:=a s;let k:=k s;let P:=chosen s;let w:=width s p
    let val:=sourceValue s p
    Function.Injective (actualChoice a (pos_a s) (side_room s) (symbols s) (printed_width s p).1) ∧
    (∀β:typedTable s,val β≠0) ∧
    Fintype.card (typedTable s)=((3*k-1).choose k)^P ∧
    2^(edges s/(132*sq s))≤Fintype.card (typedTable s) ∧ Fintype.card (typedTable s)≤2^(edges s/sq s) ∧
    (∑β:typedTable s,val β)=total (Word w) j (origin a) (rootPoint a) (evenBank P j a) (oddBank P a) ∧
    (∑β:typedTable s,val β)≠0:=by
  have same:=same_scale s p
  have C:=Fintype.card_congr (rawIndex s)
  have summed:(∑β:typedTable s,sourceValue s p β)=∑b,tableValue (Word (width s p)) (j s) (origin (a s)) (rootPoint (a s))
    (evenBank (chosen s) (j s) (a s)) (oddBank (chosen s) (a s)) b:=by
    simp only [source_eq];exact Equiv.sum_comp (rawIndex s) _
  have kp:0<k s:=by have z: a s+2≤k s:=(scaled s).2.1;omega
  dsimp only;rw [C,summed];exact ⟨unique_choice ..,fun β=>(admitted s p β).1,(table_count _ _ kp).1,same.2.1,same.2.2.1,same.2.2.2.1,same.2.2.2.2⟩

end Paper7.NativeMersenne.Scale
#print axioms Paper7.NativeMersenne.Scale.original_table
