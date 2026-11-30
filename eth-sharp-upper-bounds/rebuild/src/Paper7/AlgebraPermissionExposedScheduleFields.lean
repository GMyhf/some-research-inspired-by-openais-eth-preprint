import Paper7.AlgebraPermissionExposedScheduleSearch
import Paper7.NativePublicBinaryField

/-! The numerical dimensions consumed by the allocator are standard
MSB-first fields actually written from the measured schedule on RAM. -/
namespace Paper7.PermissionExposedScheduleFields
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree NativeBinary
  CircuitLanguages.Preparation PermissionExposedPublicPowers PermissionExposedScheduleSearch
  PermissionExposedScheduleNumbers PermissionExposedScheduleTest PermissionExposedAllocationBudget

def flip (S:Term d):Term (d+1):=S.up.minus (ResidueSlices.index d)
def expr (side:Bool) (b U Z S:Term d):=compute side b.up U.up Z.up (flip S)
def write (side:Bool) (b U Z S a:Term d):Family d:=ResidueSlices.paint (inc S) a (expr side b U Z S)

theorem boundary (b U:Term d) (v:Fin d→ℕ):(top b U).eval v=b.eval v+(U.eval v+1)*(U.eval v+1):=by
  simp only [top,inc,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem earlier (a N l p:ℕ) (hl:l≤N) (hp:p≤N):site a N l p<a+(N+1)*(N+1):=by
  simpa only [site,Nat.one_mul] using Cuboid.inside a (N+1) 1 (N+1) l 0 p (by omega) (by decide) (by omega)

theorem written (s m:ℕ) (side:Bool) (b U Z S a:Term d) (v:Fin d→ℕ) (raw:ℤ→Bool)
    (stored:State (b.eval v) (U.eval v) raw) (room:(top b U).eval v≤a.eval v)
    (lo:Z.eval v=lower s m) (hi:U.eval v=limit s m):
    let out:=rows 0 raw ((write side b U Z S a).rows v)
    view out (a.eval v) (S.eval v+1)=(BitStream.low (S.eval v+1) (if side then cap s m else bins s m) []).reverse ∧
      agree (a.eval v) out raw:=by
  let x:=if side then cap s m else bins s m
  have law (i:ℕ):(expr side b U Z S).Yields (extend v i) raw (a.eval v) (x.testBit (S.eval v-i)):=by
    have result_:=PermissionExposedScheduleSearch.computed s m side b.up U.up Z.up (flip S) (extend v i) raw (a.eval v)
      (by simpa only [Term.lifted] using stored)
      (by simpa only [boundary,Term.lifted] using room)
      (by simpa only [Term.lifted] using lo) (by simpa only [Term.lifted] using hi)
    refine ⟨result_.1,Bool.eq_iff_iff.mpr ?_⟩
    simpa only [flip,Term.minus,Term.eval,Bin.eval,ResidueSlices.index,Term.lifted,extend,Fin.lastCases_last,x] using result_.2
  obtain ⟨bits,save⟩:=ResidueSlices.painted (inc S) a (expr side b U Z S) v raw (fun i _=>(law i).1)
  refine ⟨?_,save⟩
  rw [view_ofFn,low_digits,NativePublicBinary.reverse_ofFn]
  apply congrArg List.ofFn;funext i
  exact (bits i).trans (by simpa only [Fin.rev,Fin.val_mk,Nat.add_sub_add_right,x] using (law i).2)

def second (b U S:Term d):=(top b U).plus (inc S)
def stop_ (b U S:Term d):=(second b U S).plus (inc S)
def both (b U Z S:Term d):Family d:=.seq (PermissionExposedPublicPowers.family b U)
  (.seq (write false b U Z S (top b U)) (write true b U Z S (second b U S)))

theorem generated (s m:ℕ) (b U Z S:Term d) (v:Fin d→ℕ) (raw:ℤ→Bool)
    (lo:Z.eval v=lower s m) (hi:U.eval v=limit s m):
    let a:=(top b U).eval v;let h:=S.eval v+1;let out:=rows 0 raw ((both b U Z S).rows v)
    view out a h=(BitStream.low h (bins s m) []).reverse ∧
    view out (a+h) h=(BitStream.low h (cap s m) []).reverse ∧ agree (b.eval v) out raw:=by
  let a:=(top b U).eval v;let h:=S.eval v+1;let c:=a+h
  let first_:=rows 0 raw ((PermissionExposedPublicPowers.family b U).rows v)
  let left_:=rows 0 first_ ((write false b U Z S (top b U)).rows v)
  let right_:=rows 0 left_ ((write true b U Z S (second b U S)).rows v)
  obtain ⟨pow_,save₁⟩:=PermissionExposedPublicPowers.computed b U v raw
  obtain ⟨left,save₂⟩:=written s m false b U Z S (top b U) v first_ pow_ le_rfl lo hi
  have eq:(second b U S).eval v=c:=rfl
  have ab:b.eval v≤a:=by dsimp only [a];rw [boundary];omega
  have still_:State (b.eval v) (U.eval v) left_:=by
    intro i ih j jh;exact (save₂ _ (by rw [boundary];exact earlier _ _ i j ih jh)).trans (pow_ i ih j jh)
  obtain ⟨right,save₃⟩:=written s m true b U Z S (second b U S) v left_ still_ (by rw [eq];exact Nat.le_add_right ..) lo hi
  dsimp only
  simp only [both,Family.rows,rows_append]
  change view right_ a h=_ ∧ view right_ c h=_ ∧ agree (b.eval v) right_ raw
  · refine ⟨?_,right,?_⟩
    · have same:view right_ a h=view left_ a h:=by
        rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
        exact save₃ _ (by rw [eq];change a+i.val<a+h;omega)
      exact same.trans left
    · intro j hj
      exact (save₃ _ (by rw [eq];change j<a+h;omega)).trans ((save₂ _ (hj.trans_le ab)).trans (save₁ j hj))

#print axioms written
#print axioms generated
end Paper7.PermissionExposedScheduleFields
