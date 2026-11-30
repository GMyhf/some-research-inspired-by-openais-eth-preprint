import Paper7.QuantumDoubledNames
import Paper7.QuantumRawEdgeRows

/-! Dense edge and vertex numbers for the doubled D6a instance.
The two old layers retain the original chronological edge order,
and each open final wire has exactly one ket and one bra edge. -/
noncomputable section
namespace Paper7.QuantumDoubledNames
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubled QuantumRawEdgeRows
open PermissionExposedCompactRank NativePhysicalSlots.File NativeGraphTrial
def base (gs:List (Gate n)):=4*stages gs
def span (gs:List (Gate n)) (J:Finset (Fin n)):=base gs+base gs+(opens gs J+opens gs J)
def Lcount (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):=let V:=(list_ gs x z).length;V+V+opens gs J
def Rcount (gs:List (Gate n)) (x z:Basis n):=let V:=(list_ gs x z).length;V+V
def Lname (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (e:Fin (span gs J)):Fin (Lcount gs x z J):=
  leftId gs x z J (QuantumDoubled.left gs x z J ((edgeId gs J).symm e))
def Rname (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (e:Fin (span gs J)):Fin (Rcount gs x z):=
  rightId gs x z (QuantumDoubled.right gs x z J ((edgeId gs J).symm e))
def offset (s:Bool) (a:ℕ):=if s then a else 0
theorem open_val (gs:List (Gate n)) (J:Finset (Fin n)) (i:OpenWire gs J):
    (openId gs J i).val=rank (flag gs J) i.val.val:=rfl
theorem shift_old (gs:List (Gate n)) (J:Finset (Fin n)) (s:Bool) (i:Fin (base gs)):
    (edgeId gs J (oldEdge s i)).val=offset s (base gs)+i.val:=by cases s <;>simp [edgeId,oldEdge,offset,base,Nat.add_comm]
theorem shift_final (gs:List (Gate n)) (J:Finset (Fin n)) (s:Bool) (i:OpenWire gs J):
    (edgeId gs J (.inr (i,s))).val=base gs+base gs+offset s (opens gs J)+rank (flag gs J) i.val.val:=by
  simp only [edgeId,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,finSumFinEquiv_apply_right,Fin.coe_natAdd,twice_,offset,base,open_val,Nat.add_assoc]
theorem old_ (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s:Bool) (e:Fin (base gs)):
    let j:=edgeId gs J (oldEdge s e);let v:=offset s (nodes gs)
    (Lname gs x z J j).val=v+(endpoint gs x z true e).val ∧ (Rname gs x z J j).val=v+(endpoint gs x z false e).val:=by
  simp only [Lname,Rname,Equiv.symm_apply_apply,old_left,old_right,leftId,rightId,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
    finSumFinEquiv_apply_left,Fin.coe_castAdd,twice_,Equiv.refl_apply,QuantumRawEdgeRows.count_,offset]
  constructor <;>trivial
theorem final_ (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s:Bool) (i:OpenWire gs J):
    let j:=edgeId gs J (.inr (i,s));let V:=nodes gs
    (Lname gs x z J j).val=V+V+rank (flag gs J) i.val.val ∧ (Rname gs x z J j).val=offset s V+(3*stages gs+i.val.val):=by
  have idx:(QuantumTerminal.index gs x z i.val).val=3*stages gs+i.val.val:=by
    change (prepared gs x).1.length+i.val.val=_;rw [prepared,prepare_length]
  simp only [Lname,Rname,Equiv.symm_apply_apply,QuantumDoubled.left,QuantumDoubled.right,leftId,rightId,Equiv.trans_apply,Equiv.sumCongr_apply,
    Sum.map_inr,finSumFinEquiv_apply_right,Fin.coe_natAdd,twice_,Equiv.refl_apply,QuantumRawEdgeRows.count_,offset,idx]
  constructor <;>trivial
#print axioms final_
end Paper7.QuantumDoubledNames
end
