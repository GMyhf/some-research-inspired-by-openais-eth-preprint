import Paper7.QuadraticVerifierPhysicalGateQueries
import Paper7.CircuitLanguageExplicitSource
import Paper7.NativeBinaryMemory

/-! The original fixed-width circuit spelling is followed by one ordinary
gate-number field for each designated cut position in its existing index order. -/
namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open SharedCircuit TruthCNF SelectedIndex Selected CircuitEncoding NativeBinary CircuitLanguages.Preparation

def circuit (p : Program (Gate (Fin w)) g) (o : Fin g) : Circuit (Fin w):=⟨g,table p (fun _=>none),.inr o⟩
def name (c : Fin g→Bool) (s : ℕ):ℕ:=if h:s<SelectedIndex.count c then ((index c).symm ⟨s,h⟩).val.val else 0
theorem actualName (c : Fin g→Bool) (s : Fin (SelectedIndex.count c)):name c s.val=((index c).symm s).val.val:=dif_pos s.isLt
theorem names (c : Fin g→Bool) (j : Sel c):name c (index c j).val=j.val.val:=by rw [actualName,Equiv.symm_apply_apply]
theorem unique (c : Fin g→Bool) (s : Fin (SelectedIndex.count c)) (j : Sel c):name c s.val=j.val.val↔s=index c j:=by
  rw [actualName];constructor
  · intro eq;have same:(index c).symm s=j:=Subtype.ext (Fin.ext eq)
    simpa only [Equiv.apply_symm_apply] using congrArg (index c) same
  · rintro rfl;rw [Equiv.symm_apply_apply]
theorem marked (c : Fin g→Bool) (j : Fin g): (∃s : Fin (SelectedIndex.count c),name c s.val=j.val)↔c j=true:=by
  constructor
  · rintro ⟨s,h⟩;rw [actualName] at h
    have id_:((index c).symm s).val=j:=Fin.ext h
    rw [←id_];exact ((index c).symm s).property
  · intro h;exact ⟨index c ⟨j,h⟩,names c ⟨j,h⟩⟩

def fields (B : ℕ) (f : ℕ→ℕ):(n : ℕ)→List Bool
  | 0=>[]
  | n+1=>fields B f n++Code.field B (f n)
theorem fields_length (B : ℕ) (f : ℕ→ℕ) (n : ℕ):(fields B f n).length=n*B:=by
  induction n with
  | zero=>simp [fields]
  | succ n ih=>simp only [fields,List.length_append,ih,Code.field_length,Nat.succ_mul]
theorem field_slices (B : ℕ) (f : ℕ→ℕ) (n : ℕ) (m : ℤ→Bool) (a : ℕ)
    (all_ : view m a (n*B)=fields B f n):∀i<n,view m (a+i*B) B=Code.field B (f i):=by
  induction n with
  | zero=>omega
  | succ n ih=>
    have h:view m a (fields B f n++Code.field B (f n)).length=fields B f n++Code.field B (f n):=by
      simpa only [List.length_append,fields_length,Code.field_length,Nat.succ_mul,fields] using all_
    obtain ⟨prev,new_⟩:=view_split m a _ _ h
    rw [fields_length] at prev;rw [fields_length,Code.field_length] at new_
    intro i hi;rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact ih prev i lt
    · exact new_

def file (p : Program (Gate (Fin w)) g) (o : Fin g) (c : Fin g→Bool):=
  Code.write (circuit p o)++fields (Code.width w g) (name c) (SelectedIndex.count c)
def header (w g : ℕ):=3*Code.width w g+1
def bytes (w g : ℕ):=g*(6+2*Code.width w g)+4*Code.width w g+1
theorem structure_ (p : Program (Gate (Fin w)) g) (o : Fin g) (c : Fin g→Bool):
    let m:=memory (file p o c);let B:=Code.width w g
    view m (header w g) (g*(6+2*B))=Code.block B (table p (fun _=>none)) ∧
    ExplicitAddress.numeric m (header w g+g*(6+2*B)) B=w+o.val ∧
    (∀i<SelectedIndex.count c,ExplicitAddress.numeric m (bytes w g+i*B) B=name c i) ∧
    (file p o c).length=bytes w g+SelectedIndex.count c*B:=by
  let B:=Code.width w g;let C:=circuit p o;let m:=memory (file p o c)
  let h:=List.replicate B true++[false]++Code.field B w++Code.field B g
  have head_:h.length=header w g:=by simp [h,header,Code.field_length,B];omega
  have book:(Code.write C).length=bytes w g:=Code.size C
  have full_:view m 0 (file p o c).length=file p o c:=memory_view _
  obtain ⟨base,tail_⟩:=view_split m 0 (Code.write C) _ full_
  rw [Nat.zero_add,book,fields_length] at tail_
  have spelling:Code.write C=h++(Code.block B C.table++Code.field B (Code.address C.output)):=by simp [C,h,B,circuit,Code.write,List.append_assoc]
  rw [spelling] at base
  obtain ⟨_,last_⟩:=view_split m 0 h _ base
  rw [Nat.zero_add,head_] at last_
  obtain ⟨table_,out⟩:=view_split m (header w g) _ _ last_
  rw [Code.block_length] at table_;rw [Code.block_length,Code.field_length] at out
  have room:=Code.room w g
  refine ⟨table_,ExplicitFile.numeric_field _ _ _ _ out ?_,?_,?_⟩
  · change w+o.val<2^B;change w+g+2<2^B at room;omega
  · intro i hi;apply ExplicitFile.numeric_field _ _ _ _ (field_slices B (name c) (SelectedIndex.count c) m (bytes w g) tail_ i hi)
    have small:=((index c).symm ⟨i,hi⟩).val.isLt
    rw [name,dif_pos hi];change w+g+2<2^B at room;omega
  · change (Code.write C++fields B (name c) (SelectedIndex.count c)).length=_
    rw [List.length_append,book,fields_length]

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.structure_
