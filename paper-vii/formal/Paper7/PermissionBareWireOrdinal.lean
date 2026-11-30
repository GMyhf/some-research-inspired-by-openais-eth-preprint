import Paper7.PermissionBareWireReads

/-! The two surrounding physical load bits determine the exact
prefix height, including zero and the last available ordinal. Two
ends in the same bucket receive consecutive ranks in source order. -/
namespace Paper7.PermissionBareWireReads
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open PermissionExposedFirstFit PermissionExposedPackingFormula
open DNNF.Explicit.NativeLayout (returned)

def pred_ (t:Term d):=t.minus (.constant 1)
def base (A K Q R i row col t:Term d):Formula d:=
  .binary (· && ·) (.same false (load A K Q R i row col t))
    (.binary (· || ·) (eqF t (.constant 0)) (load A K Q R i row col (pred_ t)))

theorem base_ok (A K Q R i row col t:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (q:ℕ) [NeZero q] (es:ℕ→Pair q)
    (r c:Fin q) (qq:Q.eval v=q) (rr:row.eval v=r.val) (cc:col.eval v=c.val) (hi:i.eval v≤K.eval v) (ht:t.eval v<R.eval v)
    (bank:returned (R.eval v) (K.eval v) (A.eval v) es m):
    Means (base A K Q R i row col t) v m (cut (A.eval v) (K.eval v) q (R.eval v)) (t.eval v=state (R.eval v) es (i.eval v) r c):=by
  let dst:=cut (A.eval v) (K.eval v) q (R.eval v)
  have old:=load_ok A K Q R i row col t v m q es r c qq rr cc hi ht bank
  have step:(pred_ t).eval v=t.eval v-1:=rfl
  have previous:=load_ok A K Q R i row col (pred_ t) v m q es r c qq rr cc hi (by rw [step];omega) bank
  apply equal (both _ _ (negative _ old) (either _ _ (eq_checked t (.constant 0) v m dst) previous))
  rw [step];change (¬_ ∧ (t.eval v=0 ∨ _))↔_;omega

def pick (p yes_ no_:Formula d):Formula d:=
  .binary (· || ·) (.binary (· && ·) p yes_) (.binary (· && ·) (.same false p) no_)

theorem pick_ok {p x y:Formula d} {P X Y:Prop} (p_:Means p v m t P) (x_:Means x v m t X) (y_:Means y v m t Y):
    Means (pick p x y) v m t ((P∧X)∨(¬P∧Y)):=either _ _ (both _ _ p_ x_) (both _ _ (negative _ p_) y_)

def height (A K Q R i row col t:Term d) (b:Bool):Formula d:=
  let h:=base A K Q R i row col t
  if b then pick (side A Q i row false)
    (.binary (· && ·) (.same false (eqF t (.constant 0))) (base A K Q R i row col (pred_ t))) h
  else h

def seat (A K Q R i row col t:Term d) (b:Bool):Formula d:=
  .binary (· && ·) (side A Q i row b)
    (.binary (· && ·) (chosen A K Q R i col) (height A K Q R i row col t b))

theorem seat_ok (A K Q R i row col t:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (q:ℕ) [NeZero q] (es:ℕ→Pair q)
    (r c:Fin q) (b:Bool) (qq:Q.eval v=q) (rr:row.eval v=r.val) (cc:col.eval v=c.val) (hi:i.eval v<K.eval v) (ht:t.eval v<R.eval v)
    (bank:returned (R.eval v) (K.eval v) (A.eval v) es m):
    Means (seat A K Q R i row col t b) v m (cut (A.eval v) (K.eval v) q (R.eval v))
      (r=owner (es (i.eval v)) b ∧ c=color (R.eval v) es (i.eval v) ∧ t.eval v=ordinal (R.eval v) es (i.eval v) b):=by
  have loc:=side_ok A K Q R i row v m q es r b qq rr hi bank
  have col_:=chosen_ok A K Q R i col v m q es c qq cc hi (by omega) bank
  have h:=base_ok A K Q R i row col t v m q es r c qq rr cc hi.le ht bank
  cases b with
  | false=>
    apply equal (both _ _ loc (both _ _ col_ h))
    constructor <;> rintro ⟨rfl,rfl,hh⟩ <;> exact ⟨rfl,rfl,by simpa [ordinal,offset] using hh⟩
  | true=>
    have step:(pred_ t).eval v=t.eval v-1:=rfl
    have prev:=base_ok A K Q R i row col (pred_ t) v m q es r c qq rr cc hi.le (by rw [step];omega) bank
    have loc0:=side_ok A K Q R i row v m q es r false qq rr hi bank
    have pos:=negative _ (eq_checked t (.constant 0) v m (cut (A.eval v) (K.eval v) q (R.eval v)))
    apply equal (both _ _ loc (both _ _ col_ (pick_ok loc0 (both _ _ pos prev) h)))
    rw [step];change (_ ∧ _ ∧ (_∧t.eval v≠0∧_ ∨ _))↔_
    constructor <;> rintro ⟨rfl,rfl,hh⟩ <;> refine ⟨rfl,rfl,?_⟩
    all_goals by_cases same:(es (i.eval v)).1=(es (i.eval v)).2 <;> simp [ordinal,offset,owner,same,eq_comm] at hh ⊢ <;>omega

end Paper7.PermissionBareWireReads
#print axioms Paper7.PermissionBareWireReads.seat_ok
