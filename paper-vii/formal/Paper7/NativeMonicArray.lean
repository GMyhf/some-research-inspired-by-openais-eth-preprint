import Paper7.NativeMonicHornerFile

namespace Paper7.NativeMonicArray
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision

def body (w n coeff data len dst:Term h):Family (h+1):=
  NativeMonicHorner.program w.up n.up coeff.up
    (dst.up.plus ((w.up.times (n.up.plus (.constant 1))).times (.var (Fin.last h))))
    (data.up.plus ((w.up.times len.up).times (.var (Fin.last h)))) len.up
def family (w n coeff data len dst count:Term h):Family h:=.each count (body w n coeff data len dst)
def steps (w n coeff data len dst:Term h) (v:Fin h→ℕ) (count:ℕ):List Row:=
  (List.range count).flatMap (fun j=>(body w n coeff data len dst).rows (extend v j))

theorem computed (w n coeff data len dst count:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (c:Fin (n.eval v+1)→ℤ) (z:ℕ→ℕ→ℤ)
    (cf:coeff.eval v+w.eval v*(n.eval v+1)≤dst.eval v)
    (df:data.eval v+(w.eval v*len.eval v)*count.eval v≤dst.eval v)
    (cb:∀i:Fin (n.eval v+1),view m (coeff.eval v+w.eval v*i.val) (w.eval v)=encode (w.eval v) (c i:Word (w.eval v)))
    (zb:∀j<count.eval v,∀i<len.eval v,view m (data.eval v+(w.eval v*len.eval v)*j+w.eval v*i) (w.eval v)=
      encode (w.eval v) (z j i:Word (w.eval v))) (j:ℕ) (within:j≤count.eval v):
    let out:=rows 0 m (steps w n coeff data len dst v j)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      ∀t,t<j → ∀i:Fin (n.eval v+1),view out (dst.eval v+(w.eval v*(n.eval v+1))*t+w.eval v*i.val) (w.eval v)=
        encode (w.eval v) (NativeMonicHorner.reduce c ((List.range (len.eval v)).map (z t)) i:Word (w.eval v)):=by
  induction j with
  | zero=>exact ⟨fun _ _=>rfl,by intro t ht;omega⟩
  | succ j ih=>
    have old:=ih (by omega)
    let now:=rows 0 m (steps w n coeff data len dst v j)
    have jt:j<count.eval v:=by omega
    have cnow:∀i:Fin (n.eval v+1),view now (coeff.eval v+w.eval v*i.val) (w.eval v)=encode (w.eval v) (c i:Word (w.eval v)):=by
      intro i
      apply (below_view m now (dst.eval v) _ _ old.1 ?_).trans (cb i)
      have h:=Nat.mul_le_mul_left (w.eval v) i.isLt
      rw [Nat.mul_succ] at h
      omega
    have znow:∀i<len.eval v,view now (data.eval v+(w.eval v*len.eval v)*j+w.eval v*i) (w.eval v)=
        encode (w.eval v) (z j i:Word (w.eval v)):=by
      intro i hi
      apply (below_view m now (dst.eval v) _ _ old.1 ?_).trans (zb j jt i hi)
      have x:=Nat.mul_le_mul_left (w.eval v) hi
      have y:=Nat.mul_le_mul_left (w.eval v*len.eval v) jt
      rw [Nat.mul_succ] at x y
      omega
    have upper:data.eval v+(w.eval v*len.eval v)*j+w.eval v*len.eval v≤dst.eval v:=by
      have h:=Nat.mul_le_mul_left (w.eval v*len.eval v) jt
      rw [Nat.mul_succ] at h
      omega
    have run_:=NativeMonicHorner.program_computed w.up n.up coeff.up
      (dst.up.plus ((w.up.times (n.up.plus (.constant 1))).times (.var (Fin.last h))))
      (data.up.plus ((w.up.times len.up).times (.var (Fin.last h)))) len.up (extend v j) now
    repeat rw [Term.lifted] at run_
    simp only [Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,extend,Fin.lastCases_last] at run_
    have one:=run_ c (z j) (by omega) (by omega) cnow znow
    simp only [steps,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    refine ⟨fun i hi=>(one.1 i (by omega)).trans (old.1 i hi),?_⟩
    intro t ht i
    by_cases same:t=j
    · subst t;exact one.2 i
    · have low:t<j:=by omega
      have fit:dst.eval v+(w.eval v*(n.eval v+1))*t+w.eval v*i.val+w.eval v≤
          dst.eval v+(w.eval v*(n.eval v+1))*j:=by
        have x:=Nat.mul_le_mul_left (w.eval v) i.isLt
        have y:=Nat.mul_le_mul_left (w.eval v*(n.eval v+1)) low
        rw [Nat.mul_succ] at x y
        omega
      exact (below_view now _ _ _ _ one.1 fit).trans (old.2 t low i)

end Paper7.NativeMonicArray
#print axioms Paper7.NativeMonicArray.computed
