import Paper7.NativeBarrierCompactDecode

namespace Paper7.NativeBarrierCompact
open NativeBarrierFamily NativeBarrierGeometry NativeBarrier NativeBarrierSeats
attribute [local instance] Classical.propDecidable

def specialWire (x:Index) (side:Bool) (i:Ports x.h):Wire x:=
  if side then .inr (.inl i) else .inl i

theorem special_code (x:Index) (side:Bool) (i:Ports x.h):
    (numbered x (specialWire x side i)).val=
      NativeBarrierCode.base (arity x) (copies x.h)+2^arity x*(finSumFinEquiv i).val+side.toNat:=by
  cases side
  · exact NativeBarrierCode.reserve_code x.large i false
  · exact NativeBarrierCode.reserve_code x.large i true

def mark (x:Index) (e:ℕ) (side:Bool):Prop:=∃j<2*x.h,
  e=NativeBarrierCode.base (arity x) (copies x.h)+2^arity x*j+side.toNat

theorem mark_witness (x:Index) (w:Wire x) (side:Bool):
    mark x (numbered x w).val side↔∃i:Ports x.h,w=specialWire x side i:=by
  constructor
  · rintro ⟨j,hj,eq⟩
    let i:Ports x.h:=finSumFinEquiv.symm ⟨j,by omega⟩
    have ij:(finSumFinEquiv i).val=j:=congrArg Fin.val (finSumFinEquiv.apply_symm_apply _)
    refine ⟨i,(numbered x).injective (Fin.ext ?_)⟩
    rw [special_code,ij]
    exact eq
  · rintro ⟨i,rfl⟩
    exact ⟨(finSumFinEquiv i).val,by simpa only [two_mul] using (finSumFinEquiv i).isLt,special_code x side i⟩

def isPin (x:Index):Wire x→Bool:=Sum.elim (fun _=>false) (Sum.elim (fun _=>true) (fun _=>false))

theorem mark_data (x:Index) (w:Wire x):mark x (numbered x w).val false↔main x w=true:=by
  rw [mark_witness]
  rcases w with i|i|i <;> simp [specialWire,main]

theorem mark_pin (x:Index) (w:Wire x):mark x (numbered x w).val true↔isPin x w=true:=by
  rw [mark_witness]
  rcases w with i|i|i <;> simp [specialWire,isPin]

theorem read_switch (x:Index) (bits:Ports x.h→Bool) (i:Ports x.h):
    NativeBinary.memory (NativeBarrierSource.switches bits) (finSumFinEquiv i).val=bits i:=by
  cases i with
  | inl i=>exact NativeBarrierSource.read_left bits i
  | inr i=>exact NativeBarrierSource.read_right bits i

def switched (x:Index) (bits:Ports x.h→Bool) (e:ℕ) (side:Bool):Prop:=∃j<2*x.h,
  e=NativeBarrierCode.base (arity x) (copies x.h)+2^arity x*j+side.toNat ∧
    NativeBinary.memory (NativeBarrierSource.switches bits) j=true

theorem switched_witness (x:Index) (bits:Ports x.h→Bool) (w:Wire x) (side:Bool):
    switched x bits (numbered x w).val side↔∃i:Ports x.h,w=specialWire x side i ∧ bits i=true:=by
  constructor
  · rintro ⟨j,hj,eq,bit⟩
    let i:Ports x.h:=finSumFinEquiv.symm ⟨j,by omega⟩
    have ij:(finSumFinEquiv i).val=j:=congrArg Fin.val (finSumFinEquiv.apply_symm_apply _)
    refine ⟨i,(numbered x).injective (Fin.ext ?_),?_⟩
    · rw [special_code,ij]
      exact eq
    · have h:=read_switch x bits i
      rw [ij,bit] at h
      exact h.symm
  · rintro ⟨i,rfl,bit⟩
    exact ⟨(finSumFinEquiv i).val,by simpa only [two_mul] using (finSumFinEquiv i).isLt,
      special_code x side i,(read_switch x bits i).trans bit⟩

def dataBit (x:Index) (bits:Ports x.h→Bool):Wire x→Bool:=Sum.elim bits (fun _=>false)

theorem switched_data (x:Index) (bits:Ports x.h→Bool) (w:Wire x):
    switched x bits (numbered x w).val false↔dataBit x bits w=true:=by
  rw [switched_witness]
  rcases w with i|i|i <;> simp [specialWire,dataBit]

theorem switched_pin (x:Index) (bits:Ports x.h→Bool) (w:Wire x):
    switched x bits (numbered x w).val true↔pin x bits w=true:=by
  rw [switched_witness]
  rcases w with i|i|i <;> simp [specialWire,pin]

theorem column_formula (x:Index) (w:Wire x):
    column x (owner x w)=if main x w then 0 else (numbered x w).val+1:=by
  cases w <;> rfl

theorem port_formula (x:Index) (w:Wire x):
    port x w=if main x w then
      ((numbered x w).val-NativeBarrierCode.base (arity x) (copies x.h))/2^arity x else 0:=by
  cases w with
  | inl i=>
    change (finSumFinEquiv i).val=((numbered x (specialWire x false i)).val-_)/_
    rw [special_code,Bool.toNat_false,Nat.add_zero,Nat.add_sub_cancel_left]
    rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  | inr _=>rfl

theorem table_bits (x:Index) (bits:Ports x.h→Bool) (w:Wire x):
    CircuitEncoding.Code.field 2 (row x bits w false)++
      (CircuitEncoding.Code.field 2 (row x bits w true)++[main x w,pin x bits w])=
    [false,!(pin x bits w),
      ((main x w && dataBit x bits w)||(isPin x w && !(pin x bits w))),
      (!(main x w) && (!(isPin x w)||pin x bits w)),main x w,pin x bits w]:=by
  rcases w with i|i|i
  · cases h:bits i <;> simp [row,main,pin,dataBit,isPin,h,CircuitEncoding.Code.field,List.ofFn_succ]
    <;> decide
  · cases h:bits i <;> simp [row,main,pin,dataBit,isPin,h,CircuitEncoding.Code.field,List.ofFn_succ]
    <;> decide
  · rfl

end Paper7.NativeBarrierCompact
#print axioms Paper7.NativeBarrierCompact.mark_witness
#print axioms Paper7.NativeBarrierCompact.table_bits
