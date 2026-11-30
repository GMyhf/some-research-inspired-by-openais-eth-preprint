import Paper7.NativeBarrierShift

namespace Paper7.NativeBarrierHost
open NativeBarrier NativeBarrierSeats NativeNetwork NativePackets SourceSeats Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I R:Type} [Fintype I] [CommRing R] {k r b:ℕ}
variable (γ:Word (k+1) r) (copies:I↪Fin b) (switch:I→Bool) (T:(I→Bool)→R)
local notation "F"=>packing γ copies switch T
noncomputable def packetIndex (i:I):Fin (NativeBarrierSeats.pages (k+1) r b):=
  (NativeBarrierSeats.page (k+1) r b).symm ((γ,γ),copies i)

theorem data_read (x:I→Bool) (i:I):
    colEquiv F (filled (pins γ copies switch) x) (packetIndex γ copies i) (slot k false)=x i:=
  read_seat γ copies switch T (filled (pins γ copies switch) x) (.inl i)

theorem pin_read (x:I→Bool) (i:I):
    colEquiv F (filled (pins γ copies switch) x) (packetIndex γ copies i) (slot k true)=switch i:=
  read_seat γ copies switch T (filled (pins γ copies switch) x) (.inr (.inl i))

theorem other_read (x:I→Bool) (i:I) (j:Slot (k+1)) (nozero:j≠slot k false) (noone:j≠slot k true):
    colEquiv F (filled (pins γ copies switch) x) (packetIndex γ copies i) j=false:=by
  change filled (pins γ copies switch) x ((seating γ copies).symm
    (NativeBarrierSeats.page (k+1) r b ((NativeBarrierSeats.page (k+1) r b).symm ((γ,γ),copies i)),j))=false
  rw [Equiv.apply_symm_apply]
  let e:Wires γ copies:=(seating γ copies).symm (((γ,γ),copies i),j)
  have pos:seating γ copies e=(((γ,γ),copies i),j):=(seating γ copies).apply_symm_apply _
  change filled (pins γ copies switch) x e=false
  cases he:e with
  | inl i'=>
    rw [he,data_seat] at pos
    exact (nozero (congrArg Prod.snd pos).symm).elim
  | inr z=>
    cases z with
    | inl i'=>
      rw [he,pin_seat] at pos
      exact (noone (congrArg Prod.snd pos).symm).elim
    | inr z=>rfl

theorem column_read (x:I→Bool) (i:I) (j:Slot (k+1)):
    colEquiv F (filled (pins γ copies switch) x) (packetIndex γ copies i) j=
      if j=slot k false then x i else if j=slot k true then switch i else false:=by
  by_cases zero:j=slot k false
  · rw [if_pos zero,zero];exact data_read γ copies switch T x i
  · rw [if_neg zero]
    by_cases one:j=slot k true
    · rw [if_pos one,one];exact pin_read γ copies switch T x i
    · rw [if_neg one];exact other_read γ copies switch T x i j zero one

theorem original_form (K:MatrixEntry (F).P R) (x:I→Bool) (i:I) (v:Slot (k+1)):
    form (F).P K (packetIndex γ copies i) (colEquiv F (filled (pins γ copies switch) x) (packetIndex γ copies i)) v=
      (if x i then K (packetIndex γ copies i) v (slot k false) else 0)+
      (if switch i then K (packetIndex γ copies i) v (slot k true) else 0):=by
  have separate:slot k false≠slot k true:=by intro eq;have val:=congrArg Fin.val eq;cases val
  unfold form
  have term (j:Slot (k+1)):
      (if colEquiv F (filled (pins γ copies switch) x) (packetIndex γ copies i) j then K (packetIndex γ copies i) v j else 0)=
      (if j=slot k false then (if x i then K (packetIndex γ copies i) v (slot k false) else 0) else 0)+
      (if j=slot k true then (if switch i then K (packetIndex γ copies i) v (slot k true) else 0) else 0):=by
    rw [column_read γ copies switch T]
    by_cases zero:j=slot k false
    · simp [zero,separate]
    · by_cases one:j=slot k true
      · simp [one,Ne.symm separate]
      · simp [zero,one]
  calc
    _=∑j:Slot (k+1),
      ((if j=slot k false then (if x i then K (packetIndex γ copies i) v (slot k false) else 0) else 0)+
      (if j=slot k true then (if switch i then K (packetIndex γ copies i) v (slot k true) else 0) else 0)):=by
        apply sum_congr
        · ext j;simp
        · intro j _;exact term j
    _=_:=by rw [sum_add_distrib];simp

end Paper7.NativeBarrierHost
#print axioms Paper7.NativeBarrierHost.column_read
#print axioms Paper7.NativeBarrierHost.original_form
