import Paper7.NativeMonicHorner

namespace Paper7.NativeMonicHorner
open PermissionCompanion

theorem move_bound (c a:Fin (n+1)→ℤ) (F A:ℕ)
    (fc:∀i,(c i).natAbs≤F) (ac:∀i,(a i).natAbs≤A) (i:Fin (n+1)):
    (move c a i).natAbs≤A+A*F:=by
  have shifted:(shift a i).natAbs≤A:=by
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [shift]
    · exact ac j.castSucc
  have prod:((a (Fin.last n))*c i).natAbs≤A*F:=by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (ac _) (fc i)
  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add shifted prod)

theorem insert_bound (c a:Fin (n+1)→ℤ) (F A H:ℕ) (z:ℤ)
    (fc:∀i,(c i).natAbs≤F) (ac:∀i,(a i).natAbs≤A) (zc:z.natAbs≤H) (i:Fin (n+1)):
    (insert c a z i).natAbs≤A+A*F+H:=by
  have added:(if i=0 then z else (0:ℤ)).natAbs≤H:=by split_ifs <;> simp_all
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (move_bound c a F A fc ac i) added)

theorem reduced_bound (c:Fin (n+1)→ℤ) (F H:ℕ) (fc:∀i,(c i).natAbs≤F)
    (xs:List ℤ) (data:∀z∈xs,z.natAbs≤H) (i:Fin (n+1)):
    (reduce c xs i).natAbs≤H*(F+2)^xs.length:=by
  induction xs generalizing i with
  | nil=>simp [reduce]
  | cons z zs ih=>
    have prev:∀i,(reduce c zs i).natAbs≤H*(F+2)^zs.length:=
      fun i=>ih (fun a ha=>data a (List.mem_cons_of_mem z ha)) i
    have step_:=insert_bound c (reduce c zs) F (H*(F+2)^zs.length) H z fc prev (data z (by simp)) i
    have pos:0<(F+2)^zs.length:=pow_pos (by omega) _
    change (insert c (reduce c zs) z i).natAbs≤H*(F+2)^(zs.length+1)
    rw [pow_succ]
    nlinarith

theorem binary_bound (c:Fin (n+1)→ℤ) (f b:ℕ) (fc:∀i,(c i).natAbs≤2^f)
    (xs:List ℤ) (data:∀z∈xs,z.natAbs≤2^b) (i:Fin (n+1)):
    (reduce c xs i).natAbs<2^(b+xs.length*(f+2)+1):=by
  have base:2^f+2≤2^(f+2):=by
    rw [pow_add]
    have:=Nat.two_pow_pos f
    norm_num
    omega
  have p:(2^f+2)^xs.length≤2^(xs.length*(f+2)):=by
    calc (2^f+2)^xs.length≤(2^(f+2))^xs.length:=Nat.pow_le_pow_left base _
         _=2^(xs.length*(f+2)):=by rw [←pow_mul,Nat.mul_comm (f+2)]
  have out:=(reduced_bound c (2^f) (2^b) fc xs data i).trans (Nat.mul_le_mul_left (2^b) p)
  rw [←pow_add] at out
  exact out.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

end Paper7.NativeMonicHorner
#print axioms Paper7.NativeMonicHorner.binary_bound
