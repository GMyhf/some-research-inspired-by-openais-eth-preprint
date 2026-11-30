import Paper7.NativeBarrierProbeColumns

namespace Paper7.NativeBarrierHost
open NativeBarrier NativeBarrierSeats NativeNetwork NativePackets SourceSeats Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I R:Type} [Fintype I] [CommRing R] {k r b:ℕ}
variable (γ:Word (k+1) r) (copies:I↪Fin b) (switch:I→Bool) (T:(I→Bool)→R)
local notation "F"=>packing γ copies switch T

noncomputable def omegaWeight (K:MatrixEntry (F).P R) (i:I) (x:Bool):R:=
  let p:=packetIndex γ copies i
  blend (row γ copies switch (.inl i))
    ((if x then K p (slot k false) (slot k false) else 0)+
     (if switch i then K p (slot k false) (slot k true) else 0))*
  blend (row γ copies switch (.inr (.inl i)))
    ((if x then K p (slot k true) (slot k false) else 0)+
     (if switch i then K p (slot k true) (slot k true) else 0))

theorem first_form (K:MatrixEntry (F).P R) (x:I→Bool) (i:I):
    argument T (row γ copies switch) (pins γ copies switch) F K (filled (pins γ copies switch) x) (.inl i)=
      (if x i then K (packetIndex γ copies i) (slot k false) (slot k false) else 0)+
      (if switch i then K (packetIndex γ copies i) (slot k false) (slot k true) else 0):=by
  rw [argument_seat,data_seat]
  exact original_form γ copies switch T K x i (slot k false)

theorem second_form (K:MatrixEntry (F).P R) (x:I→Bool) (i:I):
    argument T (row γ copies switch) (pins γ copies switch) F K (filled (pins γ copies switch) x) (.inr (.inl i))=
      (if x i then K (packetIndex γ copies i) (slot k true) (slot k false) else 0)+
      (if switch i then K (packetIndex γ copies i) (slot k true) (slot k true) else 0):=by
  rw [argument_seat,pin_seat]
  exact original_form γ copies switch T K x i (slot k true)

theorem all_probes (K:MatrixEntry (F).P R):
    deformation (F).P (leftValue F) (rightValue F) K=
      ∑x:I→Bool,T x*∏i,omegaWeight γ copies switch T K i (x i):=by
  rw [star_deformed]
  apply sum_congr rfl
  intro x _
  congr 1
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [free_at_any,prod_const_one,mul_one]
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [first_form,second_form]
  rfl

end Paper7.NativeBarrierHost
#print axioms Paper7.NativeBarrierHost.all_probes
