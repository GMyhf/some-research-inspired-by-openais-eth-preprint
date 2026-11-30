import Paper7.AlgebraPermissionTransferPublicSchedule

/-! From just the signed response windows the same ordinary row run
generates all public entries, performs each elimination, and returns
the source model count at its true final output address. -/
set_option maxHeartbeats 1800000
namespace Paper7.PermissionTransferPublicRun
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionTransferTables PermissionGaussianCapacity PermissionTransferReadBudget PermissionTransferGeneratedTables
  PermissionTransferPublicSchedule PermissionTransferGramOriginal PermissionTransferCombined PermissionGaussianRectangle

theorem result (h count:ℕ) (Y:ℕ→ℤ) (m:ℤ→Bool) (cnt:count≤2^h)
    (relation:sum_ (nrow h) (ncol h) (row_ h) (target h) Y=PermissionTransferCramer.den h*(count:ℤ))
    (src:∀i<nrow h,view m (w_ h*i) (w_ h)=encode (w_ h) (Y i:Word (w_ h))):
    view (rows 0 m (PermissionTransferPublicSchedule.code_ h)) (output h) (w_ h)=encode (w_ h) (count:Word (w_ h)):=by
  let r:=nrow h;let c:=ncol h;let b:=bits h;let w:=w_ h
  let mk:=marker h;let o:=one_ h;let a:=matrix_ h;let v:=vector_ h;let d:=work_ h
  let s:=rows 0 m (PermissionTransferInput.setup w r 0)
  let t:=rows 0 s (matrix h w o a);let u:=rows 0 t (vector h w o v)
  have ma:mk≤a:=by dsimp [mk,a,matrix_,one_];omega
  have av:a≤v:=Nat.le_add_right ..
  have vd:v≤d:=Nat.le_add_right ..
  have ow:o+w≤a:=le_rfl
  have fitA:a+w*(r*c)≤v:=le_rfl
  have fitV:v+w*c≤d:=le_rfl
  have init:(∀i:ℕ,i<mk → s i=m i) ∧ view s o w=encode w (1:Word w):=by
    simpa only [PermissionTransferInput.marker,PermissionTransferInput.replies,PermissionTransferInput.target,Nat.mul_zero,Nat.zero_add,
      mk,o,one_,marker] using PermissionTransferInput.ready w r 0 m
  obtain ⟨Akeep,amat⟩:=PermissionTransferGeneratedTables.table h w o a s ow init.2
  have us:view t o w=encode w (1:Word w):=(below_view s t a o w Akeep ow).trans init.2
  obtain ⟨Vkeep,vvec⟩:=PermissionTransferGeneratedTables.target_vector h w o v t (ow.trans av) us
  have unit_:view u o w=encode w (1:Word w):=(below_view t u v o w Vkeep (ow.trans av)).trans us
  have Z:=PermissionGaussianRectangle.keep fitA _ t u Vkeep amat
  have y_ (i:ℕ) (hi:i<r):view u (0+w*i) w=encode w (Y i:Word w):=by
    rw [Nat.zero_add]
    have fit:w*i+w≤mk:=by
      have u0:=PermissionJetProductCell.after w 0 i r hi
      simpa only [Nat.zero_add] using u0
    have prior (j:ℕ) (hj:j<mk):u j=m j:=(Vkeep j (hj.trans_le (ma.trans av))).trans ((Akeep j (hj.trans_le ma)).trans (init.1 j hj))
    exact (below_view m u mk (w*i) w prior fit).trans (src i hi)
  have dd:cof r c c (row_ h) (target h)=PermissionTransferCramer.den h:=PermissionTransferGramOriginal.denominator h
  have vv:sum_ r c (row_ h) (target h) Y=PermissionTransferCramer.den h*(count:ℤ):=relation
  have nz:cof r c c (row_ h) (target h)≠0:=dd ▸ PermissionTransferCramer.nonzero h
  have div:cof r c c (row_ h) (target h)∣sum_ r c (row_ h) (target h) Y:=by rw [dd,vv];exact dvd_mul_right ..
  have yr:0+w*r≤d:=by rw [Nat.zero_add];exact (ma.trans av).trans vd
  have calc_:=PermissionTransferCombined.value r c b a v 0 o d u (row_ h) (target h) Y (PermissionTransferReadBudget.height h)
    (fitA.trans vd) fitV yr ((ow.trans av).trans vd) Z vvec y_ unit_ nz div (dd ▸ den_fit h) (vv ▸ product_fit h count cnt)
  rw [PermissionTransferPublicSchedule.code_,rows_append,rows_append,rows_append]
  apply calc_.trans
  change encode w ((sum_ r c (row_ h) (target h) Y/cof r c c (row_ h) (target h):ℤ):Word w)=_
  rw [dd,vv,Int.mul_ediv_cancel_left _ (PermissionTransferCramer.nonzero h),Int.cast_natCast]

#print axioms result
end Paper7.PermissionTransferPublicRun
