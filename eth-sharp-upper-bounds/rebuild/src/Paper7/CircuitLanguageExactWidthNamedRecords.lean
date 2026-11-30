import Paper7.CircuitLanguageExactWidthNamedFields

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open NativeBoolean Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactMemory CompactOutput
open QuerySegments

def chosen (N : Term k) (test : Formula (k+1)) (item : Slot (k+1)):Slot k:=⟨pick N test item.mask,pick N test item.data⟩
theorem unique_choice (N : Term k) (test : Formula (k+1)) (item : Slot (k+1)) (v : Fin k→ℕ) (m : ℤ→Bool) (a : ℕ)
    (small:a≤N.eval v) (unique_:∀j≤N.eval v,test.value (extend v j) m=true↔j=a):
    (chosen N test item).see v m=item.see (extend v a) m:=by
  simp only [chosen,Slot.see,pick_value N test _ v m a small unique_]

theorem Known.lift (h:Known D N w B v m) (p : ℕ):Known D N.up w.up B.up (extend v p) m:=by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [capacity_value,Term.lifted] using h.memory_
  · simpa only [Term.lifted] using h.size_
  · simpa only [Term.lifted] using h.inputs_
  · simpa only [Term.lifted] using h.width_

def preceding (t y : Term k):=t.minus (y.plus (.constant 1))
def joint (N B w t j : Term k) (f : Bool→Bool→Bool):Slot k:=
  let y:=last k
  let x:=last (k+1)
  chosen N (checkRun t.up y) (chosen N.up (checkRun (preceding t.up y).up x)
    (WitnessRows.slot (binaryField N.up.up B.up.up w.up.up x y.up f) j.up.up))
theorem streak_small (D : Description) (t : ℕ):streak (history D t)≤D.write.length:=by
  have length_:=congrArg List.length (List.takeWhile_append_dropWhile (p:=tick?) (l:=history D t))
  simp only [List.length_append,history,List.length_reverse,List.length_take] at length_
  unfold streak history;omega
theorem symbols_small (D : Description):D.write.length≤fileLength D:=by change _≤D.write.length*7;omega

theorem binary_slot (N B w t j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (h:Known D N w B v m)
    (f : Bool→Bool→Bool) (inside:t.eval v≤D.write.length):
    let hist:=history D (t.eval v);let y:=streak hist;let x:=streak (hist.drop (y+1))
    (joint N B w t j f).see v m=(wireBytes (B.eval v) D.inputs f x y)[j.eval v]?:=by
  let T:=t.eval v
  let y:=streak (history D T)
  let x:=streak (history D (T-(y+1)))
  have Ns:D.write.length≤N.eval v:=h.size_ ▸ symbols_small D
  have ys:y≤N.eval v:=(streak_small ..).trans Ns
  have xs:x≤N.eval v:=(streak_small ..).trans Ns
  let V:=extend v y
  have pre:(preceding t.up (last k)).eval V=T-(y+1):=by simp only [preceding,Term.minus,Term.plus,Term.eval,Bin.eval,V,Term.lifted,last_at,T]
  have xpick (u : ℕ) (_:u≤N.up.eval V):
      (checkRun (preceding t.up (last k)).up (last (k+1))).value (extend V u) m=true↔u=x:=by
    have pp:=check_run D N.up.up (preceding t.up (last k)).up (last (k+1)) (extend V u) m ((h.lift y).lift u).memory_
      (by simpa only [V,Term.lifted] using Ns) (by rw [Term.lifted,pre];exact (Nat.sub_le ..).trans inside)
    simpa only [Term.lifted,pre,last_at,x] using pp
  have ypick (u : ℕ) (_:u≤N.eval v):(checkRun t.up (last k)).value (extend v u) m=true↔u=y:=by
    simpa only [Term.lifted,last_at,y,T] using check_run D N.up t.up (last k) (extend v u) m (h.lift u).memory_
      (by simpa only [Term.lifted] using Ns) (by simpa only [Term.lifted] using inside)
  rw [joint,unique_choice N _ _ v m y ys ypick,unique_choice N.up _ _ V m x (by simpa only [V,Term.lifted] using xs) xpick]
  have okay:=binary_value ((h.lift y).lift x) (last (k+1)) (last k).up f
    (by simpa only [last_at,←h.size_] using xs) (by simpa only [Term.lifted,last_at,←h.size_] using ys)
  have result:=WitnessRows.slot_value _ _ _ _ okay j.up.up
  simp only [Term.lifted,last_at] at result
  simpa only [V,T,y,x,remaining D _ _ inside] using result

def entry (N B w t j : Term k):Slot k:=choose (lane_ t 2) (WitnessRows.slot (literalField N B false) j)
  (choose (lane_ t 3) (WitnessRows.slot (literalField N B true) j)
  (choose (lane_ t 4) (joint N B w t j xor)
  (choose (lane_ t 5) (joint N B w t j xor) (choose (lane_ t 6) (joint N B w t j (· && ·)) skip))))

theorem entry_value (N B w t j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (h:Known D N w B v m) (small:t.eval v≤N.eval v):
    (entry N B w t j).see v m=(at_ D.write (t.eval v)).bind (fun o=>(bytes_ (B.eval v) D.inputs o)[j.eval v]?):=by
  let T:=t.eval v
  have tag (b : Fin 7):=(lane_value D N t b v m h.memory_ small)
  rw [entry,see_choose,see_choose,see_choose,see_choose,see_choose,see_skip]
  simp only [tag]
  by_cases inside:T<D.write.length
  · have read:Streaming.sym .blank D.write (t.eval v)=D.write[T]:=by
      change Streaming.sym .blank D.write (T:ℤ)=D.write[T]
      simp only [Streaming.sym,if_neg (Int.natCast_nonneg _).not_gt,Int.toNat_natCast,List.getElem?_eq_getElem inside,Option.getD_some]
    rw [read,at_,List.getElem?_eq_getElem inside]
    have trans (f : Bool→Bool→Bool):=binary_slot N B w t j v m h f inside.le
    have lit (b : Bool):=WitnessRows.slot_value _ _ _ _ (literal_value h b) j
    cases q:D.write[T] with
    | tick=>rfl
    | divider=>rfl
    | blank=>rfl
    | literal b=>cases b <;>exact lit _
    | finish op=>cases op <;>exact trans _
  · have atEnd:D.write.length≤t.eval v:=Nat.le_of_not_gt inside
    have end_:Streaming.sym .blank D.write (t.eval v)=.blank:=by simp [Streaming.sym,List.getElem?_eq_none atEnd]
    rw [end_,at_,List.getElem?_eq_none atEnd];rfl

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.entry_value
