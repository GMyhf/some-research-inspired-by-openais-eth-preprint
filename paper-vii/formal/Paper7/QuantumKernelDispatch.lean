import Paper7.QuantumKernelEqualityRow
import Paper7.QuantumKernelRowCases

/-! Choose the original color, ket/bra copy, or equality terminal from the
actual combined D1 address. Vertex names use the same bijections as
the printed doubled graph. -/
noncomputable section
namespace Paper7.QuantumKernelDispatch
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumDoubled QuantumLocalArchive
open QuantumKernelRequest QuantumKernelLayout QuantumKernelPacked QuantumKernelPacket QuantumKernelRow
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField
def twiceV (P:Params k):=(V0 P).plus (V0 P)
def oldRow (P:Params k) (row:Term k) (bra:Bool):=if bra then row.minus (V0 P) else row
def chooseLayer (P:Params k) (row:Term k) (f:Bool→Term k→Plan k):Plan k:=
  switch (.pure_ (less row (V0 P))) (f false row) (f true (row.minus (V0 P)))
def old (left:Bool) (P:Params k) (row:Term k):=
  chooseLayer P row (fun bra j=>QuantumKernelRow.plan true left bra P j)
def call (both left:Bool) (P:Params k) (row:Term k):Plan k:=
  if both then if left then switch (.pure_ (less row (twiceV P))) (old true P row)
    (QuantumKernelEquality.plan P (row.minus (twiceV P))) else old false P row
  else QuantumKernelRow.plan false left false P row
def leftNumber (s:Bool) (P:Params k):=if s then (twiceV P).plus (P 3) else V0 P
def localNumber (s left:Bool) (P:Params k):=if left then P 8 else (P 8).minus (leftNumber s P)
def plan (s left:Bool) (P:Params k):=call s left P (localNumber s left P)
theorem size_ (q:Query s) (P:Params k) (v:Fin k→ℕ) (valid:Valid q P v):(leftNumber s P).eval v=lefts s q.i:=by
  have V:=V0_ q P v valid
  cases s
  · exact V
  · change (V0 P).eval v+(V0 P).eval v+(P 3).eval v=_;rw [V,valid 3];rfl
theorem local_ (q:Query s) (left:Bool) (P:Params k) (v:Fin k→ℕ) (valid:Valid q P v):
    (localNumber s left P).eval v=q.localID (!left):=by
  cases left
  · change (P 8).eval v-(leftNumber s P).eval v=_;rw [valid 8,size_ q P v valid];rfl
  · exact valid 8
theorem left_old (i:Source) (a:Row i.gs i.x i.z) (bra:Bool):
    (leftId i.gs i.x i.z i.J (.inl (a,bra))).val=offset bra (list_ i.gs i.x i.z).length+a.val:=by
  simp only [leftId,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,finSumFinEquiv_apply_left,Fin.coe_castAdd,twice_,Equiv.refl_apply,offset]
theorem left_open (i:Source) (j:OpenWire i.gs i.J):
    (leftId i.gs i.x i.z i.J (.inr j)).val=(list_ i.gs i.x i.z).length+(list_ i.gs i.x i.z).length+(openId i.gs i.J j).val:=by
  simp only [leftId,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,finSumFinEquiv_apply_right,Fin.coe_natAdd]
theorem right_old (i:Source) (a:Row i.gs i.x i.z) (bra:Bool):
    (rightId i.gs i.x i.z (a,bra)).val=offset bra (list_ i.gs i.x i.z).length+a.val:=twice_ .. 
theorem picked (q:Query s) (P:Params k) (row:Term k) (f:Bool→Term k→Plan k) (m:ℤ→Bool) (C U:ℕ) (v:Fin k→ℕ)
    (valid:Valid q P v) (bra:Bool) (a:Row q.i.gs q.i.x q.i.z)
    (where_:row.eval v=offset bra (list_ q.i.gs q.i.x q.i.z).length+a.val):
    text_ U m C (chooseLayer P row f) v=text_ U m C (f bra (oldRow P row bra)) v ∧ (oldRow P row bra).eval v=a.val:=by
  have V:=V0_ q P v valid
  rw [chooseLayer,switch_,show (Rel.pure_ (less row (V0 P))).holds v m C↔row.eval v<(V0 P).eval v from less_ ..,V]
  cases bra with
  | false=>simp only [offset,Bool.false_eq_true,↓reduceIte,Nat.zero_add] at where_;rw [if_pos (where_ ▸ a.isLt)];exact ⟨rfl,where_⟩
  | true=>
    change row.eval v=(list_ q.i.gs q.i.x q.i.z).length+a.val at where_
    rw [if_neg (by omega)];refine ⟨rfl,?_⟩;change row.eval v-(V0 P).eval v=a.val;rw [V,where_];omega
#print axioms picked
end Paper7.QuantumKernelDispatch
end
