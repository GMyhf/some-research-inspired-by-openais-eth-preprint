import Paper7.AlgebraPermissionExposedPackingChoice

/-! Each physical Boolean assignment for a class load implements the
same one- or two-endpoint update as the numerical first-fit run. -/
namespace Paper7.PermissionExposedPackingUpdate
open PermissionExposedFirstFit PermissionExposedPackingBits PermissionExposedPackingCode
  PermissionExposedPackingFormula PermissionExposedPackingReads
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
variable {q:ℕ} [NeZero q]

theorem update (p:Params (Term d)) (v:Fin d→ℕ) (x b R i:ℕ) (spec:pvals p v=⟨x,b,q,R,i⟩)
    (es:ℕ→Pair q) (m:ℤ→Bool) (readable:x+(2*i+2)*q≤b) (src:Source x i es m)
    (r c:Fin q) (t:ℕ) (ht:t<R) (row col time_:Term d) (rv:row.eval v=r.val) (cv:col.eval v=c.val) (tv:time_.eval v=t):
    Means (updateF p row col time_) v (model m b R es) (place b q R i (r.val+2) c t)
      (t<state R es (i+1) r c):=by
  let dst:=place b q R i (r.val+2) c t
  let ref_:=model m b R es
  have base:=before_base b q R i (r.val+2) c.val t
  have one:=endpoint p v x b R i dst spec es m readable src base false r row rv
  have two:=endpoint p v x b R i dst spec es m readable src base true r row rv
  have now_:=old_load p v x b R i spec es m r c t (r.val+2) c.val t ht row col time_ rv cv tv
  have prior_ (j:ℕ):Means (occupancy p row col (prev_ time_ j)) v ref_ dst (t-j<state R es i r c):=
    old_load p v x b R i spec es m r c (t-j) (r.val+2) c.val t ((Nat.sub_le ..).trans_lt ht) row col (prev_ time_ j)
      rv cv (by change time_.eval v-j=t-j;rw [tv])
  have zero_:Means (eqF time_ (.constant 0)) v ref_ dst (t=0):=
    equal (eq_checked _ _ v ref_ dst) (by change time_.eval v=0 ↔ t=0;rw [tv])
  have low_:Means (low time_ 1) v ref_ dst (t<2):=
    equal (eq_checked _ _ v ref_ dst) (by change time_.eval v-1=0 ↔ t<2;omega)
  have flag:=second_row p v x b R i spec es m (by omega) c (r.val+2) c.val t (by omega) col cv
  apply equal (either _ _ now_ (both _ _ flag (either _ _ (both _ _ (either _ _ one two) (either _ _ zero_ (prior_ 1)))
    (both _ _ (both _ _ one two) (either _ _ low_ (prior_ 2))))))
  simpa only [owner,Bool.false_eq_true,_root_.if_false,_root_.if_true,and_assoc] using
    (update_bit (state R es i) (es i) (color R es i) r c t).symm

theorem all_cells (p:Params (Term d)) (v:Fin d→ℕ) (x b R i:ℕ) (spec:pvals p v=⟨x,b,q,R,i⟩)
    (es:ℕ→Pair q) (m:ℤ→Bool) (reserve:2≤R) (readable:x+(2*i+2)*q≤b) (src:Source x i es m)
    (room:∃u,fits R (state R es i) (es i) u) (h:ℕ) (hh:h<q+2) (c:Fin q) (t:ℕ) (ht:t<R)
    (level col pos:Term d) (hv:level.eval v=h) (cv:col.eval v=c.val) (tv:pos.eval v=t):
    (body p level col pos).Yields v (model m b R es) (place b q R i h c t) (values R es i h c.val t):=by
  have convert_ (f:Formula d) {z:Prop} [Decidable z] (pf:Means f v (model m b R es) (place b q R i h c t) z)
      (eq:values R es i h c.val t=decide z):f.Yields v (model m b R es) (place b q R i h c t) (values R es i h c.val t):=by
    refine ⟨pf.1,Bool.eq_iff_iff.mpr ?_⟩;rw [eq,decide_eq_true_eq];exact pf.2
  by_cases first_:h=0
  · have proof_:Means (body p level col pos) v (model m b R es) (place b q R i h c t)
        (fits R (state R es i) (es i) c):=by
      rw [first_]
      exact PermissionExposedPackingFormula.if_true _ _ _ _ (hv.trans first_)
        (PermissionExposedPackingChoice.fit p v x b R i spec es m reserve readable src c t col cv)
    exact convert_ _ proof_ (by simp [values,first_,c.isLt])
  by_cases second_:h=1
  · have proof_:Means (body p level col pos) v (model m b R es) (place b q R i h c t) (c=color R es i):=by
      rw [second_]
      exact PermissionExposedPackingFormula.if_false _ _ _ _ (by change level.eval v≠0;omega)
        (PermissionExposedPackingFormula.if_true _ _ _ _ (hv.trans second_)
          (PermissionExposedPackingChoice.pick p v x b R i spec es m (by omega) c t col cv room))
    exact convert_ _ proof_ (by simp [values,second_,c.isLt])
  · let r:Fin q:=⟨h-2,by omega⟩
    have rvalue:r.val+2=h:=by dsimp [r];omega
    have hd:Means (updateF p (prev_ level 2) col pos) v (model m b R es) (place b q R i h c t)
        (t<state R es (i+1) r c):=rvalue ▸ update p v x b R i spec es m readable src r c t ht (prev_ level 2) col pos
          (by change level.eval v-2=h-2;rw [hv]) cv tv
    apply convert_ _ (PermissionExposedPackingFormula.if_false _ _ _ _ (by change level.eval v≠0;omega)
      (PermissionExposedPackingFormula.if_false _ _ _ _ (by change level.eval v≠1;omega) hd))
    have hr:h-2<q:=r.isLt
    simp [values,c.isLt,first_,second_,hr,r]

#print axioms update
#print axioms all_cells
end Paper7.PermissionExposedPackingUpdate
