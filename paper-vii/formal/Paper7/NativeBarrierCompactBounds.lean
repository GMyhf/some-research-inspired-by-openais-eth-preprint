import Paper7.NativeBarrierCompactRecords

namespace Paper7.NativeBarrierCompact
open NativeBarrierFamily NativeBarrierGeometry NativeBarrier NativeBarrierSeats

theorem geometry_sizes (x:Index):
    64^arity x≤count x ∧ copies x.h≤count x ∧
      64^arity x*64^arity x*copies x.h≤count x ∧ 2^arity x≤count x:=by
  let R:=64^arity x
  let c:=copies x.h
  let L:=2^arity x
  have rp:0<R:=by unfold R;positivity
  have cp:0<c:=by have h:=capacity x.h x.large;have hh:=x.large;unfold c;omega
  have lp:0<L:=Nat.two_pow_pos _
  have ppos:0<R*R*c:=Nat.mul_pos (Nat.mul_pos rp rp) cp
  change R≤R*R*c*L ∧ c≤R*R*c*L ∧ R*R*c≤R*R*c*L ∧ L≤R*R*c*L
  have P:R*R*c≤R*R*c*L:=Nat.le_mul_of_pos_right _ lp
  refine ⟨?_,?_,P,Nat.le_mul_of_pos_left _ ppos⟩
  · exact (Nat.le_mul_of_pos_right R rp).trans
      ((Nat.le_mul_of_pos_right (R*R) cp).trans P)
  · exact (Nat.le_mul_of_pos_left c (Nat.mul_pos rp rp)).trans P

theorem count_positive (x:Index):0<count x:=
  (Nat.two_pow_pos _).trans_le (geometry_sizes x).2.2.2

theorem column_bound (x:Index) (v:Unit⊕Pin x):column x v≤count x:=by
  cases v with
  | inl _=>exact Nat.zero_le _
  | inr j=>exact (numbered x (.inr j)).isLt

theorem port_bound (x:Index) (w:Wire x):port x w≤count x:=by
  cases w with
  | inl i=>
    have h:(finSumFinEquiv i).val<2*x.h:=by simpa only [two_mul] using (finSumFinEquiv i).isLt
    exact h.le.trans ((capacity x.h x.large).trans (geometry_sizes x).2.1)
  | inr _=>exact Nat.zero_le _

theorem numbers_bound (x:Index) (w:Wire x) (j:Fin 7):numbers x w j≤count x:=by
  let z:=seating (NativeBarrierCode.gamma (arity x)) (reserve x.h x.large) w
  have sizes:=geometry_sizes x
  fin_cases j
  · exact (numbered x w).isLt.le
  · exact column_bound x (owner x w)
  · exact (NativeBarrierCode.packet (arity x) 64 (copies x.h) z.1).isLt.le.trans sizes.2.2.1
  · exact z.2.isLt.le.trans sizes.2.2.2
  · exact (NativeBarrierCode.word (arity x) 64 (cell z).1).isLt.le.trans sizes.1
  · exact (NativeBarrierCode.word (arity x) 64 (cell z).2).isLt.le.trans sizes.1
  · exact port_bound x w

theorem width_fits (h:ℕ):h^2+1<2^width h:=by
  let l:=Nat.clog 2 (h+2)
  have room:h+2≤2^l:=Nat.le_pow_clog (by decide) _
  have square:(h+2)^2≤(2^l)^2:=Nat.pow_le_pow_left room 2
  have form:2^width h=2*(2^l)^2:=by
    unfold width
    rw [pow_succ',show 2*Nat.clog 2 (h+2)=Nat.clog 2 (h+2)*2 by omega,pow_mul]
  rw [form]
  nlinarith

theorem numbers_fit (x:Index) (w:Wire x) (j:Fin 7):numbers x w j<2^width x.h:=by
  have bound:count x≤x.h^2:=by rw [count_mass];exact (size x.h x.large).1
  exact ((numbers_bound x w j).trans bound).trans_lt ((Nat.lt_succ_self _).trans (width_fits x.h))

theorem compact_length (i:Input_):(file i).length≤30*i.1.h^2*Nat.clog 2 (i.1.h+2):=by
  let h:=i.1.h
  let l:=Nat.clog 2 (h+2)
  let Q:=7*width h+6
  have positive:1≤l:=Nat.clog_pos (by decide) (by omega)
  have overhead:8*h+3≤3*h^2:=by have large:=i.1.large;change 4≤h at large;nlinarith
  have row_:Q+3≤30*l:=by unfold Q width l;omega
  rw [file_length]
  calc
    8*h+mass h*Q+3≤8*h+h^2*Q+3:=by
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right Q (size h i.1.large).1) (8*h)) 3
    _≤h^2*(Q+3):=by nlinarith
    _≤h^2*(30*l):=Nat.mul_le_mul_left _ row_
    _=30*h^2*l:=by ring

theorem polynomial_length (i:Input_):(file i).length≤30*(i.1.h+1)^3:=by
  have log_:Nat.clog 2 (i.1.h+2)≤ i.1.h+1:=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (by have h:=Nat.lt_two_pow_self (n:=i.1.h+1);omega)
  apply (compact_length i).trans
  calc
    30*i.1.h^2*Nat.clog 2 (i.1.h+2)≤30*i.1.h^2*(i.1.h+1):=Nat.mul_le_mul_left _ log_
    _≤30*(i.1.h+1)^3:=by nlinarith

end Paper7.NativeBarrierCompact
#print axioms Paper7.NativeBarrierCompact.numbers_fit
#print axioms Paper7.NativeBarrierCompact.compact_length
