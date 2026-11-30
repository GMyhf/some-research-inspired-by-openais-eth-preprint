import Paper7.NativeEuclidGuard

namespace Paper7.NativeRational

def quotientAt (a b j:ℕ):ℕ:=(euclidRun a b j).1/(euclidRun a b j).2

theorem run_succ (a b j:ℕ):euclidRun a b (j+1)=euclidStep (euclidRun a b j):=by
  exact Function.iterate_succ_apply' euclidStep j (a,b)

theorem run_bound (a b m:ℕ) (ab:a≤m) (bb:b≤m) (j:ℕ):
    (euclidRun a b j).1≤m ∧ (euclidRun a b j).2≤m:=by
  induction j with
  | zero=>exact ⟨ab,bb⟩
  | succ j ih=>
    rw [run_succ,euclidStep]
    split_ifs
    · exact ih
    · exact ⟨ih.2,(Nat.mod_le _ _).trans ih.1⟩

end Paper7.NativeRational

namespace Paper7.NativeEuclidLoop
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def body (w a dst d:Term h):Family (h+1):=
  NativeEuclidRound.round w.up a.up (dst.up.plus (w.up.times (.var (Fin.last h)))) d.up
def program (w a dst d N:Term h):Family h:=.each N (body w a dst d)
def steps (w a dst d:Term h) (v:Fin h→ℕ) (j:ℕ):List Row:=
  (List.range j).flatMap (fun i=>(body w a dst d).rows (extend v i))

theorem computed (w a dst d N:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x y:ℕ)
    (xw:x<2^w.eval v) (yw:y<2^w.eval v)
    (space:dst.eval v+w.eval v*N.eval v≤a.eval v) (fit:a.eval v+2*w.eval v≤d.eval v)
    (ax:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) x [])
    (by_:view m (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) y [])
    (j:ℕ) (within:j≤N.eval v):
    let out:=rows 0 m (steps w a dst d v j)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      (∀i<j,view out (dst.eval v+w.eval v*i) (w.eval v)=BitStream.low (w.eval v) (NativeRational.quotientAt x y i) []) ∧
      view out (a.eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.euclidRun x y j).1 [] ∧
      view out (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.euclidRun x y j).2 []:=by
  induction j with
  | zero=>exact ⟨fun _ _=>rfl,by intro i hi;omega,ax,by_⟩
  | succ j ih=>
    have old:=ih (by omega)
    let now:=rows 0 m (steps w a dst d v j)
    have ab:=NativeRational.run_bound x y (2^w.eval v-1) (by omega) (by omega) j
    have run_:=NativeEuclidRound.computed w.up a.up (dst.up.plus (w.up.times (.var (Fin.last h)))) d.up
      (extend v j) now (NativeRational.euclidRun x y j).1 (NativeRational.euclidRun x y j).2
    simp only [Term.lifted,Term.plus,Term.eval,Bin.eval,Term.times_value,extend,Fin.lastCases_last] at run_
    have stepfit:dst.eval v+w.eval v*j+w.eval v≤a.eval v:=by
      have h:=Nat.mul_le_mul_left (w.eval v) (show j+1≤N.eval v by omega)
      rw [Nat.mul_succ] at h
      omega
    have hit:=run_ (by omega) (by omega) stepfit fit old.2.2.1 old.2.2.2
    simp only [steps,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    refine ⟨fun i hi=>(hit.1 i (by omega)).trans (old.1 i hi),?_,?_,?_⟩
    · intro i hi
      by_cases eq_:i=j
      · subst i;exact hit.2.1
      · have lo:i<j:=by omega
        have fit_:dst.eval v+w.eval v*i+w.eval v≤dst.eval v+w.eval v*j:=by
          have h:=Nat.mul_le_mul_left (w.eval v) lo
          rw [Nat.mul_succ] at h
          omega
        exact (below_view now _ _ _ _ hit.1 fit_).trans (old.2.1 i lo)
    · rw [NativeRational.run_succ];exact hit.2.2.1
    · rw [NativeRational.run_succ];exact hit.2.2.2

theorem executed (w a dst d N:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x y:ℕ)
    (xw:x<2^w.eval v) (yw:y<2^w.eval v)
    (space:dst.eval v+w.eval v*N.eval v≤a.eval v) (fit:a.eval v+2*w.eval v≤d.eval v)
    (ax:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) x [])
    (by_:view m (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) y []):
    let out:=rows 0 m ((program w a dst d N).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      (∀i<N.eval v,view out (dst.eval v+w.eval v*i) (w.eval v)=BitStream.low (w.eval v) (NativeRational.quotientAt x y i) []) ∧
      view out (a.eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.euclidRun x y (N.eval v)).1 [] ∧
      view out (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.euclidRun x y (N.eval v)).2 []:=
  computed w a dst d N v m x y xw yw space fit ax by_ (N.eval v) le_rfl

end Paper7.NativeEuclidLoop
#print axioms Paper7.NativeEuclidLoop.executed
