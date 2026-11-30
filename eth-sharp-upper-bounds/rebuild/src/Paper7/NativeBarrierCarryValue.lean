import Paper7.NativeBarrierTable

/-! The two possible carries of ordinary binary addition, in the
source's least-significant-bit order, with the final carry discarded. -/
namespace Paper7.NativeBarrierCarry
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
def digit (c x y:Bool):ℕ:=(c.toNat+x.toNat+y.toNat)%2
def next (c x y:Bool):Bool:=decide (2≤c.toNat+x.toNat+y.toNat)
theorem bit_balance (c x y:Bool):c.toNat+x.toNat+y.toNat=digit c x y+2*(next c x y).toNat:=by
  cases c <;> cases x <;> cases y <;> decide
theorem digit_small (c x y:Bool):digit c x y<2:=Nat.mod_lt _ (by decide)

structure Trace where
  carry:Bool
  lower:ℕ
def follow:(n:ℕ)→(Fin n→Bool×Bool)→Trace
  | 0,_=>⟨false,0⟩
  | n+1,x=>
    let old:=follow n (fun i=>x i.castSucc)
    let hi:=x (Fin.last n)
    ⟨next old.carry hi.1 hi.2,old.lower+2^n*digit old.carry hi.1 hi.2⟩
def numeral {n:ℕ} (x:Fin n→Bool):ℕ:=∑i,if x i then 2^i.val else 0
def assignment {n:ℕ} (x:Fin n→Bool×Bool):NativeBarrier.Ports n→Bool:=
  Sum.elim (fun i=>(x i).1) (fun i=>(x i).2)

theorem numeral_last {n:ℕ} (x:Fin (n+1)→Bool):
    numeral x=numeral (fun i:Fin n=>x i.castSucc)+2^n*(x (Fin.last n)).toNat:=by
  rw [numeral,Fin.sum_univ_castSucc]
  change numeral (fun i:Fin n=>x i.castSucc)+(if x (Fin.last n) then 2^n else 0)=_
  cases x (Fin.last n) <;> simp

theorem balanced (n:ℕ) (x:Fin n→Bool×Bool):
    numeral (fun i=>(x i).1)+numeral (fun i=>(x i).2)=
      (follow n x).lower+2^n*(follow n x).carry.toNat:=by
  induction n with
  | zero=>simp [numeral,follow]
  | succ n ih=>
    let old:=follow n (fun i=>x i.castSucc)
    let hi:=x (Fin.last n)
    have prev:numeral (fun i:Fin n=>(x i.castSucc).1)+numeral (fun i:Fin n=>(x i.castSucc).2)=old.lower+2^n*old.carry.toNat:=ih _
    calc
      _=old.lower+2^n*(old.carry.toNat+hi.1.toNat+hi.2.toNat):=by
        rw [numeral_last,numeral_last]
        dsimp only [hi]
        nlinarith [prev]
      _=old.lower+2^n*(digit old.carry hi.1 hi.2+2*(next old.carry hi.1 hi.2).toNat):=by rw [bit_balance]
      _=_:=by change _=(old.lower+2^n*digit old.carry hi.1 hi.2)+2^(n+1)*(next old.carry hi.1 hi.2).toNat;rw [pow_succ];ring

theorem lower_bound (n:ℕ) (x:Fin n→Bool×Bool):(follow n x).lower<2^n:=by
  induction n with
  | zero=>exact Nat.zero_lt_one
  | succ n ih=>
    have old:=ih (fun i=>x i.castSucc)
    have bit:=digit_small (follow n (fun i=>x i.castSucc)).carry (x (Fin.last n)).1 (x (Fin.last n)).2
    change (follow n (fun i=>x i.castSucc)).lower+
      2^n*digit (follow n (fun i=>x i.castSucc)).carry (x (Fin.last n)).1 (x (Fin.last n)).2<2^(n+1)
    rw [pow_succ]
    nlinarith

theorem actual_remainder (n:ℕ) (x:Fin n→Bool×Bool):
    (numeral (fun i=>(x i).1)+numeral (fun i=>(x i).2))%2^n=(follow n x).lower:=by
  rw [balanced,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lower_bound n x)]

theorem source_entry (n:ℕ) (x:Fin n→Bool×Bool):
    NativeBarrier.tableNat n (assignment x)=1+CanonicalLift.a n*(follow n x).lower:=by
  have value:NativeBarrier.number (assignment x)=numeral (fun i=>(x i).1)+numeral (fun i=>(x i).2):=by
    rw [NativeBarrier.number,Fintype.sum_sum_type]
    rfl
  rw [NativeBarrier.tableNat,value,CanonicalLift.q,actual_remainder]

end Paper7.NativeBarrierCarry
#print axioms Paper7.NativeBarrierCarry.balanced
#print axioms Paper7.NativeBarrierCarry.source_entry
