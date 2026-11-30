import Paper7.QuantumNativeNetwork
import Paper7.QuantumDoubledNetwork

/-! The terminal segment of a named wire is a concrete late index in
the same compiled tensor list that the native edge owners use. Its
incoming end is unchanged by the fixed output boundary value. -/
noncomputable section
namespace Paper7.QuantumTerminal
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork
def sizeB (gs:List (Gate n)) (x:Basis n):=(prepared gs x).1.length
theorem length_ (gs:List (Gate n)) (x z:Basis n):(list_ gs x z).length=sizeB gs x+n:=by
  rw [list_,emitted,List.length_append,finished,List.length_ofFn];rfl
def index (gs:List (Gate n)) (x z:Basis n) (i:Fin n):Fin (list_ gs x z).length:=
  ⟨sizeB gs x+i.val,by rw [length_];exact Nat.add_lt_add_left i.isLt _⟩
def earlier (gs:List (Gate n)) (x z:Basis n) (j:Fin (sizeB gs x)):Fin (list_ gs x z).length:=
  ⟨j.val,by rw [length_];omega⟩
theorem final_tensor (gs:List (Gate n)) (x z:Basis n) (i:Fin n):
    (list_ gs x z)[(index gs x z i).val]=Tensor.segment ((prepared gs x).2.start i) (.boundary (z i)) ((prepared gs x).2.mat i):=by
  simp only [list_,emitted,index,sizeB,prepared,List.getElem_append_right (by omega : (prepare gs 0 (start x)).1.length≤(prepare gs 0 (start x)).1.length+i.val),
    Nat.add_sub_cancel_left,finished,List.getElem_ofFn]
theorem earlier_tensor (gs:List (Gate n)) (x z:Basis n) (j:Fin (sizeB gs x)):
    (list_ gs x z)[(earlier gs x z j).val]=(prepared gs x).1[j.val]:=by
  simp only [list_,emitted,earlier,prepared,List.getElem_append_left (show j.val<(prepare gs 0 (start x)).1.length from j.isLt)]
def split_ (gs:List (Gate n)) (x z:Basis n):Fin (list_ gs x z).length≃Fin (sizeB gs x)⊕Fin n:=
  (finCongr (length_ gs x z)).trans finSumFinEquiv.symm
theorem first (gs:List (Gate n)) (x z:Basis n) (j:Fin (sizeB gs x)):
    (split_ gs x z).symm (.inl j)=earlier gs x z j:=by apply Fin.ext;rfl
theorem last (gs:List (Gate n)) (x z:Basis n) (i:Fin n):
    (split_ gs x z).symm (.inr i)=index gs x z i:=by apply Fin.ext;rfl
theorem is_uniform (gs:List (Gate n)) (x z:Basis n) (i:Fin n) (s t:Internal gs)
    (hits:∀e,endpoint gs x z false e=index gs x z i→s e=t e):
    ((prepared gs x).2.start i).read (extend s)=((prepared gs x).2.start i).read (extend t):=by
  cases h:((prepared gs x).2.start i) with
  | boundary=>rfl
  | port p=>
    change extend s p=extend t p
    by_cases inside:p<4*stages gs
    · let e:Fin (4*stages gs):=⟨p,inside⟩
      have own:endpoint gs x z false e=index gs x z i:=by
        apply (located ..).mpr;rw [final_tensor,h];simp [half,segmentCount,hit,e]
      simp only [extend,dif_pos inside];exact hits e own
    · simp [extend,inside]
#print axioms is_uniform
end Paper7.QuantumTerminal
end
