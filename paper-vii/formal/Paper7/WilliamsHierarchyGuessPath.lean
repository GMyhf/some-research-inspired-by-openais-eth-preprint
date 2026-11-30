import Paper7.WilliamsHierarchyGuess
import Paper7.WilliamsHierarchyPackedCheck

namespace Paper7.WilliamsHierarchy.Guess
open WordSimulation.MultiTape NativeDfsControl.Files
theorem nil_ (s:Config 2 1 2):device.travel s []=s:=rfl
theorem cons_ (s:Config 2 1 2) (b:Bool) (v:Word):device.travel s (b::v)=device.travel (step (device.table b) s) v:=rfl
theorem paint (l v r:Word):device.travel (view forward (l.length:ℤ) (l++(List.replicate v.length true++r))) v=
    view forward ((l++v).length:ℤ) ((l++v)++r):=by
  induction v generalizing l with
  | nil=>simp [Device.travel]
  | cons b v ih=>
    rw [cons_,List.length_cons,List.replicate_succ,List.cons_append,next]
    have h:=ih (l++[b])
    simpa only [List.append_assoc,List.singleton_append,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_add,Nat.cast_one] using h
theorem rewind (W:Word) (v:Word) (z:ℕ) (fits:z+v.length≤W.length):
    device.travel (view rev ((z:ℤ)+v.length-1) W) v=view rev ((z:ℤ)-1) W:=by
  induction v with
  | nil=>simp [Device.travel]
  | cons b v ih=>
    rw [cons_]
    have h:z+v.length<W.length:=by rw [List.length_cons] at fits;omega
    rw [show (z:ℤ)+(b::v).length-1=((z+v.length:ℕ):ℤ) by simp only [List.length_cons,Nat.cast_add,Nat.cast_one];ring,retreat W _ h b]
    simpa only [Nat.cast_add] using ih h.le
theorem phases (x a w:Word) (b c:Bool) (len:w.length=a.length):
    device.travel (view forward 0 (medium x (tally a.length))) (a++b::(w++[c]))=
      view last 0 (medium x a):=by
  have p:=paint [] a (false::x)
  change device.travel (view forward 0 (medium x (tally a.length))) a=view forward (a.length:ℤ) (medium x a) at p
  rw [device.append,p,cons_]
  rw [show medium x a=a++false::x from rfl,turn,device.append]
  have r:=rewind (medium x a) w 0 (by simp only [Nat.zero_add,len,medium,List.length_append,List.length_cons];omega)
  simp only [Nat.cast_zero,zero_add,len,zero_sub,Int.reduceNeg] at r
  unfold medium at r;rw [r,cons_,home,nil_]
theorem complete (x v:Word) (T:ℕ) (length_:v.length=2*T+2):
    device.travel (view forward 0 (medium x (tally T))) v=view last 0 (medium x (v.take T)):=by
  let a:=v.take T;let i:Fin v.length:=⟨T,by omega⟩
  let b:=v[i.val];let w:=(v.drop (T+1)).take T
  let j:Fin v.length:=⟨2*T+1,by omega⟩;let c:=v[j.val]
  have va:a.length=T:=by simp only [a,List.length_take,length_];omega
  have vw:w.length=T:=by simp only [w,List.length_take,List.length_drop,length_];omega
  have last_:v.drop (2*T+1)=[c]:=by
    rw [←List.getElem_cons_drop j.isLt];change v[j.val]::v.drop (2*T+1+1)=[c]
    rw [show 2*T+1+1=v.length by omega,List.drop_length]
  have rest:w++[c]=v.drop (T+1):=by
    have g:=List.take_append_drop T (v.drop (T+1));rw [List.drop_drop] at g
    change w++v.drop (T+1+T)=_ at g
    rw [show T+1+T=2*T+1 by omega,last_] at g;exact g
  have eq_:a++b::(w++[c])=v:=by rw [rest];change v.take T++v[T]::v.drop (T+1)=v;rw [List.getElem_cons_drop i.isLt,List.take_append_drop]
  have go:=phases x a w b c (vw.trans va.symm);rw [va,eq_] at go;exact go
end Paper7.WilliamsHierarchy.Guess
#print axioms Paper7.WilliamsHierarchy.Guess.complete
