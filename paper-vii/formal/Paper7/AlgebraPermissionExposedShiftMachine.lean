import Paper7.AlgebraPermissionExposedCountShift

/-! The returned count is shifted in a chronological bit table. Each
output bit reads at most its predecessor, its left neighbor and the
current declaration flag, with a separate original empty-clause test. -/
namespace Paper7.PermissionExposedShiftMachine
open PermissionExposedCountShift WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter

def spot (b w i j:ℕ):=Cuboid.index b 1 w i 0 j
def cellT (b w i j:Term d):=Cuboid.operand b (.constant 1) w i (.constant 0) j
def pred_ (a:Term d):=a.minus (.constant 1)
def formula (a flags bad b w i j:Term d):Formula d:=
  let bit:=fun u=>Formula.bit (cellT b w (pred_ i) u)
  .branch i (.constant 0) (Formula.choose (.bit bad) (.fixed false) (.bit (a.plus j)))
    (Formula.choose (.bit (flags.plus (pred_ i))) (.branch j (.constant 0) (.fixed false) (bit (pred_ j))) (bit j))
def reference (m:ℤ→Bool) (b w x:ℕ) (bad:Bool) (flags:ℕ→Bool):ℤ→Bool:=
  Cuboid.view m b 1 w (fun i _ j=>(value x bad flags i).testBit j)
theorem located (b w i j:Term d) (v:Fin d→ℕ):(cellT b w i j).eval v=spot (b.eval v) (w.eval v) (i.eval v) (j.eval v):=by
  simp only [cellT,Cuboid.operand_value,Term.eval,spot]
theorem at_ (m:ℤ→Bool) (b w x:ℕ) (bad:Bool) (flags:ℕ→Bool) (i j:ℕ) (hj:j<w):
    reference m b w x bad flags (spot b w i j)=(value x bad flags i).testBit j:=
  Cuboid.view_cell m b 1 w _ i 0 j (by decide) hj

theorem checked (a f empty b w i j:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (x:ℕ) (bad:Bool) (flags:ℕ→Bool)
    (hi:i.eval v≤n) (hj:j.eval v<w.eval v) (init:a.eval v+w.eval v≤b.eval v) (fr:f.eval v+n≤b.eval v)
    (er:empty.eval v<b.eval v) (input:∀k<w.eval v,m (a.eval v+k:ℕ)=x.testBit k) (eb:m (empty.eval v)=bad)
    (read_:∀k<n,m (f.eval v+k:ℕ)=flags k):
    (formula a f empty b w i j).Yields v (reference m (b.eval v) (w.eval v) x bad flags)
      (spot (b.eval v) (w.eval v) (i.eval v) (j.eval v)) ((value x bad flags (i.eval v)).testBit (j.eval v)):=by
  let r:=reference m (b.eval v) (w.eval v) x bad flags
  let dst:=spot (b.eval v) (w.eval v) (i.eval v) (j.eval v)
  have same:agree (b.eval v) m r:=Cuboid.view_before m _ _ _ _
  have bound:b.eval v≤dst:=by dsimp [dst,spot,Cuboid.index];omega
  by_cases iz:i.eval v=0
  · apply Formula.branch_yields _ _ _ _ _ _ _ _ (fun _=>?_) (fun ne=>False.elim (ne iz))
    have key:=Formula.bit_yields empty v r (er.trans_le bound) ((same _ er).symm.trans eb)
    have ra:(a.plus j).eval v=a.eval v+j.eval v:=rfl
    have al:a.eval v+j.eval v<b.eval v:=by omega
    have old:=Formula.bit_yields (a.plus j) v r (ra.trans_lt (al.trans_le bound))
      (show r ((a.plus j).eval v)=x.testBit (j.eval v) from (same _ al).symm.trans (input _ hj))
    have z:=Formula.choose_yields _ _ _ key (Formula.fixed_yields false v r dst) old
    change Formula.Yields _ v r dst ((value x bad flags (i.eval v)).testBit (j.eval v))
    rw [show (value x bad flags (i.eval v)).testBit (j.eval v)=(if bad then 0 else x).testBit (j.eval v) by rw [iz,PermissionExposedCountShift.initial]];cases bad <;> simpa only [Bool.false_eq_true,if_false,if_true,Nat.zero_testBit] using z
  · let k:=i.eval v-1
    have ii:i.eval v=k+1:=by dsimp [k];omega
    have kk:k<n:=by omega
    have prior (u:Term d) (lt:u.eval v<w.eval v):(Formula.bit (cellT b w (pred_ i) u)).Yields v r dst
        ((value x bad flags k).testBit (u.eval v)):=by
      have eq:(cellT b w (pred_ i) u).eval v=spot (b.eval v) (w.eval v) k (u.eval v):=located .. 
      apply Formula.bit_yields
      · rw [eq];change _<spot (b.eval v) (w.eval v) (i.eval v) (j.eval v);rw [ii]
        exact Cuboid.before_next _ 1 _ k 0 _ 0 _ (by decide) lt
      · rw [eq];exact at_ _ _ _ _ _ _ _ _ lt
    have flag:f.eval v+k<b.eval v:=by omega
    have key:=Formula.bit_yields (f.plus (pred_ i)) v r (flag.trans_le bound) ((same _ flag).symm.trans (read_ _ kk))
    have shifted:(Formula.branch j (.constant 0) (.fixed false) (.bit (cellT b w (pred_ i) (pred_ j)))).Yields v r dst
        (if j.eval v=0 then false else (value x bad flags k).testBit (j.eval v-1)):=by
      apply Formula.branch_yields
      · intro e;change j.eval v=0 at e;rw [if_pos e];exact Formula.fixed_yields .. 
      · intro ne;change j.eval v≠0 at ne;rw [if_neg ne];exact prior (pred_ j) (by change j.eval v-1<w.eval v;omega)
    apply Formula.branch_yields _ _ _ _ _ _ _ _ (fun yes=>False.elim (iz yes)) (fun _=>?_)
    change Formula.Yields _ v r dst ((value x bad flags (i.eval v)).testBit (j.eval v))
    rw [show (value x bad flags (i.eval v)).testBit (j.eval v)=_ from (congrArg (fun t=>(value x bad flags t).testBit (j.eval v)) ii).trans (PermissionExposedCountShift.bits x bad flags k (j.eval v))]
    exact Formula.choose_yields _ _ _ key shifted (prior j hj)

#print axioms checked
end Paper7.PermissionExposedShiftMachine
