import Paper7.AlgebraPermissionModulusLift

/-! Replacing a public size by the dyadic ceiling of that same size
keeps the literal irreducible mask and every lifted field coefficient. -/
noncomputable section
namespace Paper7.OrdinaryMenuDecode
open PermissionModulusWinner PermissionModulusWords PermissionModulusCandidate
open PermissionModulusSchedule PermissionModulusOriginal
open scoped Polynomial BigOperators
theorem winner_below (e Q:ℕ)(he:0<e)(cap:2^e≤Q):winner e Q he cap<2^e:=by
  obtain ⟨x,hx,irr⟩:=exists_monic e he
  exact (Nat.find_min' (exists_ e Q he cap) ⟨hx.trans_le cap,(pass_iff e x Q he cap).mpr irr⟩).trans_lt hx
theorem winner_le (e Q T:ℕ)(he:0<e)(left:2^e≤Q)(right:2^e≤T):
    winner e Q he left≤winner e T he right:=by
  have h:=(winner_spec e T he right).2
  exact Nat.find_min' (exists_ e Q he left) ⟨(winner_below e T he right).trans_le left,(pass_iff e _ Q he left).mpr h⟩
theorem winner_independent (e Q T:ℕ)(he:0<e)(left:2^e≤Q)(right:2^e≤T):
    winner e Q he left=winner e T he right:=le_antisymm (winner_le ..) (winner_le ..)
theorem number_equal {s t:ℕ}(h:degree s=degree t):number s=number t:=by
  let pick (d n:ℕ):ℕ:=if he:0<d then if hr:2^d≤n then winner d n he hr else 0 else 0
  have eq_(v:ℕ):number v=pick (degree v) (count v):=by
    dsimp only [pick];rw [dif_pos (capacity v).2.2.1,dif_pos (capacity v).1];rfl
  rw [eq_,eq_,h]
  have hr:2^(degree t)≤count s:=h ▸ (capacity s).1
  simp only [pick,dif_pos (capacity t).2.2.1,dif_pos hr,dif_pos (capacity t).1]
  exact winner_independent ..
theorem identical {s t:ℕ}(h:degree s=degree t):PermissionModulusLift.lifted s=PermissionModulusLift.lifted t:=by
  have num:=number_equal h
  let polynomial (e k:ℕ):TruncatedProbeMenu.Base[X]:=Polynomial.X^e+
    ∑i:Fin e,Polynomial.C (PermissionModulusLift.scalar (k.testBit i.val))*Polynomial.X^i.val
  change polynomial (degree s) (number s)=polynomial (degree t) (number t)
  rw [h,num]
theorem dyadic_degree {s:ℕ}(hs:2≤s):degree (2^(Nat.clog 2 s))=degree s:=by
  unfold degree log_ edges
  have bound:s≤2^Nat.clog 2 s:=Nat.le_pow_clog (by decide) s
  rw [Nat.max_eq_right (hs.trans bound),Nat.max_eq_right hs,Nat.clog_pow 2 _ (by decide)]
end Paper7.OrdinaryMenuDecode
#print axioms Paper7.OrdinaryMenuDecode.identical
#print axioms Paper7.OrdinaryMenuDecode.dyadic_degree
