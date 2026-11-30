import Paper7.NativeBarrierHost
import Paper7.AlgebraPermissionUniversalMatrix

namespace Paper7.NativeBarrierHost
open NativeBarrier NativeBarrierSeats NativeNetwork NativePackets NativeCauchy MeshRatio Finset SourceSeats
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I R:Type} [Fintype I] [CommRing R] {k r b:ℕ}
variable (γ:Word (k+1) r) (copies:I↪Fin b) (switch:I→Bool) (T:(I→Bool)→R)
local notation "F"=>packing γ copies switch T

theorem argument_seat (K:MatrixEntry (F).P R) (x:Wires γ copies→Bool) (e:Wires γ copies):
    argument T (row γ copies switch) (pins γ copies switch) F K x e=
      form (F).P K ((NativeBarrierSeats.page (k+1) r b).symm (seating γ copies e).1)
        (colEquiv F x ((NativeBarrierSeats.page (k+1) r b).symm (seating γ copies e).1)) (seating γ copies e).2:=rfl

theorem read_seat (x:Wires γ copies→Bool) (e:Wires γ copies):
    colEquiv F x ((NativeBarrierSeats.page (k+1) r b).symm (seating γ copies e).1) (seating γ copies e).2=x e:=by
  change x ((seating γ copies).symm
    (NativeBarrierSeats.page (k+1) r b ((NativeBarrierSeats.page (k+1) r b).symm (seating γ copies e).1),(seating γ copies e).2))=x e
  rw [Equiv.apply_symm_apply]
  exact congrArg x ((seating γ copies).symm_apply_apply e)

variable (φ:TruncatedProbeMenu.Base→+*R)
include φ
theorem previous_zero (p:Fin (NativeBarrierSeats.pages (k+1) r b)) (j:Fin ((F).P.cols p)):
    weights (F).P (prev (k+1)) (0:R) p (slot k false) j=0:=by
  rw [PermissionUniversalMatrix.previous φ,prev_node]
  change (if (-1:ℤ)=(j.val:ℤ)-0 then (-1:R) else 0)=0
  rw [if_neg (by omega)]

theorem previous_one (p:Fin (NativeBarrierSeats.pages (k+1) r b)) (j:Fin ((F).P.cols p)):
    weights (F).P (prev (k+1)) (0:R) p (slot k true) j=
      if j=slot k false then (-1:R) else 0:=by
  rw [PermissionUniversalMatrix.previous φ,prev_node]
  change (if (-1:ℤ)=(j.val:ℤ)-1 then (-1:R) else 0)=_
  have eq:((-1:ℤ)=(j.val:ℤ)-1)↔j=slot k false:=by
    constructor
    · intro h;apply Fin.ext;change j.val=0;omega
    · intro h;rw [h];rfl
  simp only [eq]

theorem first_argument (x:Wires γ copies→Bool) (i:I):
    argument T (row γ copies switch) (pins γ copies switch) F
      (weights (F).P (prev (k+1)) (0:R)) x (.inl i)=0:=by
  rw [argument_seat,data_seat]
  unfold form
  apply sum_eq_zero
  intro j _
  change (if colEquiv F x _ j then weights (F).P (prev (k+1)) (0:R) _ (slot k false) j else 0)=0
  rw [previous_zero γ copies switch T φ]
  simp

theorem second_argument (x:Wires γ copies→Bool) (i:I):
    argument T (row γ copies switch) (pins γ copies switch) F
      (weights (F).P (prev (k+1)) (0:R)) x (.inr (.inl i))=
      if x (.inl i) then (-1:R) else 0:=by
  rw [argument_seat,pin_seat]
  let p:Fin (NativeBarrierSeats.pages (k+1) r b):=(NativeBarrierSeats.page (k+1) r b).symm ((γ,γ),copies i)
  change (∑j:Fin ((F).P.cols p),if colEquiv F x p j then weights (F).P (prev (k+1)) (0:R) p (slot k true) j else 0)=_
  calc
    _=(if colEquiv F x p (slot k false) then weights (F).P (prev (k+1)) (0:R) p (slot k true) (slot k false) else 0):=by
      apply Finset.sum_eq_single (slot k false)
      · intro j _ ne
        rw [previous_one γ copies switch T φ,if_neg ne]
        simp
      · simp
    _=_:=by
      rw [previous_one γ copies switch T φ,if_pos rfl]
      have read:=read_seat γ copies switch T x (.inl i)
      change colEquiv F x p (slot k false)=x (.inl i) at read
      rw [read]

theorem completed:
    deformation (F).P (leftValue F) (rightValue F) (weights (F).P (prev (k+1)) (0:R))=
      T switch*∏i,if switch i then (-1:R) else 1:=by
  rw [star_deformed]
  have factors (x:I→Bool):
      (∏e:Wires γ copies,blend (row γ copies switch e)
        (argument T (row γ copies switch) (pins γ copies switch) F (weights (F).P (prev (k+1)) (0:R)) (filled (pins γ copies switch) x) e))=
      ∏i,if x i=switch i then (if switch i then (-1:R) else 1) else 0:=by
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
    simp only [first_argument γ copies switch T φ,data_at_zero,prod_const_one,one_mul,
      second_argument γ copies switch T φ,filled,Sum.elim_inl,pin_at_negative,free_at_any,mul_one]
  simp_rw [factors]
  exact selected switch T

end Paper7.NativeBarrierHost
#print axioms Paper7.NativeBarrierHost.completed
