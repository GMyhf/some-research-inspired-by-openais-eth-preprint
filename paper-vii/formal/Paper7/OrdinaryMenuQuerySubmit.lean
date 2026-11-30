import Paper7.OrdinaryMenuQueryReturn

/-! The genuine submitted word, including the empty address, comes
from the bytes of the framed output of the preceding ordinary call.
The elapsed-time scan uses the true dedicated port. -/
namespace Paper7.OrdinaryMenuPublic.QueryReturn
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl Relativized
open Relativized.Counter Relativized.WitnessEditor Scratch.Map FiniteOracle
set_option maxRecDepth 2000
abbrev Runs (A:Word→Bool) (t n:ℕ) (s u:Config 11 3 2) := FiniteOracle.Goes device A t n s u
theorem pair (A:Word→Bool) (t:ℕ) (x l q tail:Word) (b v:Bool) :
    let y:=l++true::v::tail
    Runs A t 2 (frame 0 b x y q 0 l.length q.length)
      (frame 0 b x y (q++[v]) 0 (l.length+2:ℕ) (q.length+1:ℕ)) := by
  let y:=l++true::v::tail
  have tag:media y l.length 0=true:=(before l true (v::tail)).2
  have data:media y (l.length+1:ℕ) 0=v:=by
    simpa only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] using
      (before (l++[true]) v tail).2
  have data':media y ((l.length:ℤ)+1) 0=v:=by simpa only [Nat.cast_add,Nat.cast_one] using data
  let e:Edit:=⟨1,b,.stay,.right,.stay,.keep,.keep,.keep⟩
  have first:Runs A t 1 (frame 0 b x y q 0 l.length q.length) (frame 1 b x y q 0 (l.length+1:ℕ) q.length):=by
    apply FiniteOracle.Goes.one
    simpa only [e,Move.int,Move.code,displacement,Nat.cast_add,Nat.cast_one,Int.add_zero,ite_true,ite_false] using
      moved A t 0 b x y q x y q 0 l.length q.length e (by simp [selected,route,tag,e]) (kept _ _) (kept _ _) (kept _ _)
  let f:Edit:=⟨0,b,.stay,.right,.right,.keep,.keep,.set v⟩
  have second:Runs A (t+1) 1 (frame 1 b x y q 0 (l.length+1:ℕ) q.length)
      (frame 0 b x y (q++[v]) 0 (l.length+2:ℕ) (q.length+1:ℕ)):=by
    apply FiniteOracle.Goes.one
    simpa [f,Move.int,Move.code,displacement,Int.add_assoc] using
      moved A (t+1) 1 b x y q x y (q++[v]) 0 (l.length+1:ℕ) q.length f
        (by simp [selected,route,data',f]) (kept _ _) (kept _ _) (append q v)
  exact FiniteOracle.Goes.then_ (R:=device) (A:=A) (elapsed:=t) (t:=1) (u:=1)
    (x:=frame 0 b x y q 0 l.length q.length) (y:=frame 1 b x y q 0 (l.length+1:ℕ) q.length)
    (z:=frame 0 b x y (q++[v]) 0 (l.length+2:ℕ) (q.length+1:ℕ)) first second

theorem copied (A:Word→Bool) (t:ℕ) (x l pre q tail:Word) (b:Bool) :
    let y:=l++(pairs q++tail)
    Runs A t (2*q.length) (frame 0 b x y pre 0 l.length pre.length)
      (frame 0 b x y (pre++q) 0 (l.length+2*q.length:ℕ) (pre++q).length) := by
  induction q generalizing l pre t with
  | nil=>simp [pairs,FiniteOracle.Goes,Relativized.Machine.execute]
  | cons v qs ih=>
    let y:=l++true::v::(pairs qs++tail)
    have first:=pair A t x l pre (pairs qs++tail) b v
    have rest:=ih (t+2) (l++[true,v]) (pre++[v])
    have off:l.length+2+2*qs.length=l.length+2*(qs.length+1):=by omega
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,List.append_assoc,
      List.cons_append,List.nil_append,Nat.reduceAdd,off] at rest
    change Runs A t (2*(qs.length+1)) (frame 0 b x y pre 0 l.length pre.length)
      (frame 0 b x y (pre++v::qs) 0 (l.length+2*(qs.length+1):ℕ) (pre++v::qs).length)
    rw [show 2*(qs.length+1)=2+2*qs.length by omega]
    apply first.then_
    simpa only [y,List.length_append,List.length_cons,show 2*(qs.length+1)=2+2*qs.length by omega] using rest

theorem called (A:Word→Bool) (t:ℕ) (x pre q:Word) (b:Bool) (room:q.length≤t) :
    Runs A t 1 (frame 0 b x (pre++[false]) q 0 pre.length q.length)
      (frame 2 (A q) x pre q 0 ((pre.length:ℤ)-1) q.length) := by
  let y:=pre++[false]
  let s:=state 0 b x y q 0 pre.length q.length
  let next:=fun value:Bool=>(⟨2,value,.stay,.left,.stay,.keep,.clear,.keep⟩:Edit)
  have stopBit:media y pre.length 0=false:=(before pre false []).2
  have actual:program s.pc s.regs (scanned s.mem)=.ask (event (next false) (scanned s.mem))
      (event (next true) (scanned s.mem)):=by
    change lift _ (route 0 b (media y pre.length 0) _ _)=_
    rw [stopBit]
    rfl
  apply FiniteOracle.Goes.one
  have raw:=FiniteOracle.submit program 2 (by decide) 0 0 (fun _=>false) A t actual
  change device.tick A t (frame 0 b x y q 0 pre.length q.length)=
    FiniteOracle.config (operate s.mem (if A (device.scan (frame 0 b x y q 0 pre.length q.length) 0 t)
      then event (next true) (scanned s.mem) else event (next false) (scanned s.mem))) at raw
  rw [port _ _ _ _ _ _ _ _ _ room] at raw
  refine raw.trans ?_
  cases answer:A q <;>simp only [Bool.false_eq_true,if_false,if_true]
  · simpa [next,Move.int,Move.code,displacement,sub_eq_add_neg] using
      applied 0 b x y q x pre q 0 pre.length q.length (next false) (kept _ _) (removed pre false) (kept _ _)
  · simpa [next,Move.int,Move.code,displacement,sub_eq_add_neg] using
      applied 0 b x y q x pre q 0 pre.length q.length (next true) (kept _ _) (removed pre false) (kept _ _)

theorem first_half (A:Word→Bool) (t:ℕ) (x q:Word) :
    Runs A t (2*q.length+1) (frame 0 false x (record q) [] 0 0 0)
      (frame 2 (A q) x (pairs q) q 0 (((pairs q).length:ℤ)-1) q.length) := by
  have pre:=copied A t x [] [] q [false] false
  have ready:Runs A t (2*q.length) (frame 0 false x (record q) [] 0 0 0)
      (frame 0 false x (pairs q++[false]) q 0 (pairs q).length q.length):=by
    simpa only [record,List.nil_append,List.length_nil,Nat.zero_add,pairs_size] using pre
  exact ready.then_ (called A (t+2*q.length) x (pairs q) q false (by omega))
end Paper7.OrdinaryMenuPublic.QueryReturn
#print axioms Paper7.OrdinaryMenuPublic.QueryReturn.copied
#print axioms Paper7.OrdinaryMenuPublic.QueryReturn.first_half
