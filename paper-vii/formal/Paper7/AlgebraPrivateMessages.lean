import Paper7.AlgebraPositiveCost

/-! Fixed-width private messages expanded into actual binary protocol
trees. An alternating pair of local simulations pays only the public
control width plus one flag per handoff. -/

namespace Paper7.PrivateMessages
open FourierProtocol PositiveProtocol
variable {X Y L R:Type}
abbrev Bits (b:ℕ):=Fin b→Bool

def askL : (b:ℕ)→(X→Bits b)→(Bits b→Tree X Y)→Tree X Y
  | 0,_,k=>k Fin.elim0
  | b+1,m,k=>.alice (fun x=>m x 0)
      (askL b (fun x i=>m x i.succ) (fun z=>k (Fin.cons true z)))
      (askL b (fun x i=>m x i.succ) (fun z=>k (Fin.cons false z)))

def askR : (b:ℕ)→(Y→Bits b)→(Bits b→Tree X Y)→Tree X Y
  | 0,_,k=>k Fin.elim0
  | b+1,m,k=>.bob (fun y=>m y 0)
      (askR b (fun y i=>m y i.succ) (fun z=>k (Fin.cons true z)))
      (askR b (fun y i=>m y i.succ) (fun z=>k (Fin.cons false z)))

theorem cons_msg {b:ℕ} (m:Bits (b+1)):Fin.cons (m 0) (fun i=>m i.succ)=m:=Fin.cons_self_tail _

theorem left (b:ℕ) (m:X→Bits b) (k:Bits b→Tree X Y) (x:X) (y:Y):
    (askL b m k).eval x y=(k (m x)).eval x y ∧ length (askL b m k) x y=b+length (k (m x)) x y:=by
  induction b with
  | zero=>have e:(Fin.elim0:Bits 0)=m x:=funext (fun i=>Fin.elim0 i);simp [askL,e]
  | succ b ih=>
    have sub (z:Bool):=(ih (fun x i=>m x i.succ) (fun v=>k (Fin.cons z v)))
    have eq:=cons_msg (m x)
    cases h:m x 0 <;> simp only [h] at eq <;> simp [askL,Tree.eval,length,h,sub,eq] <;> omega

theorem right (b:ℕ) (m:Y→Bits b) (k:Bits b→Tree X Y) (x:X) (y:Y):
    (askR b m k).eval x y=(k (m y)).eval x y ∧ length (askR b m k) x y=b+length (k (m y)) x y:=by
  induction b with
  | zero=>have e:(Fin.elim0:Bits 0)=m y:=funext (fun i=>Fin.elim0 i);simp [askR,e]
  | succ b ih=>
    have sub (z:Bool):=(ih (fun y i=>m y i.succ) (fun v=>k (Fin.cons z v)))
    have eq:=cons_msg (m y)
    cases h:m y 0 <;> simp only [h] at eq <;> simp [askR,Tree.eval,length,h,sub,eq] <;> omega

inductive Action (b:ℕ) (M:Type) where
  | halt:Bool→Action b M
  | send:Bits b→M→Action b M

namespace Action
variable {b:ℕ} {M:Type}
def crossing : Action b M→Bool | .halt _=>false | .send _ _=>true
def state : Action b M→Bits b | .halt _=>fun _=>false | .send q _=>q
def memory (old:M):Action b M→M | .halt _=>old | .send _ v=>v
def decision : Action b M→Bool | .halt v=>v | .send _ _=>false
end Action

variable {b:ℕ} (localL:Bits b→L→Action b L) (localR:Bits b→R→Action b R)

def run : ℕ→Bool→Bits b→L→R→Bool×ℕ
  | 0,_,_,_,_=>(false,0)
  | n+1,true,q,l,r=>match localL q l with
    | .halt a=>(a,0)
    | .send s l'=>let p:=run n false s l' r;(p.1,p.2+1)
  | n+1,false,q,l,r=>match localR q r with
    | .halt a=>(a,0)
    | .send s r'=>let p:=run n true s l r';(p.1,p.2+1)

def protocol : ℕ→Bool→Bits b→(X→L)→(Y→R)→Tree X Y
  | 0,_,_,_,_=>.leaf (fun _=>false)
  | n+1,true,q,l,r=>
    let a:=fun x=>localL q (l x)
    .alice (fun x=>(a x).crossing)
      (askL b (fun x=>(a x).state) (fun s=>protocol n false s (fun x=>(a x).memory (l x)) r))
      (.alice (fun x=>(a x).decision) (.leaf (fun _=>true)) (.leaf (fun _=>false)))
  | n+1,false,q,l,r=>
    let a:=fun y=>localR q (r y)
    .bob (fun y=>(a y).crossing)
      (askR b (fun y=>(a y).state) (fun s=>protocol n true s l (fun y=>(a y).memory (r y))))
      (.leaf (fun y=>(a y).decision))

theorem simulated (n:ℕ) (side:Bool) (q:Bits b) (l:X→L) (r:Y→R) (x:X) (y:Y):
    let p:=run localL localR n side q (l x) (r y)
    let T:=protocol localL localR n side q l r
    T.eval x y=p.1 ∧ length T x y≤(b+1)*p.2+2:=by
  dsimp only
  induction n generalizing side q l r with
  | zero=>simp [protocol,run,Tree.eval,length]
  | succ n ih=>
    cases side
    · cases h:localR q (r y) with
      | halt a=>simp [protocol,run,Tree.eval,length,h,Action.crossing,Action.decision]
      | send s v=>
        let rr:=fun y=>(localR q (r y)).memory (r y)
        have sub:=ih true s l rr
        have rrY:rr y=v:=by simp [rr,h,Action.memory]
        rw [rrY] at sub
        have m:=right b (fun y=>(localR q (r y)).state) (fun t=>protocol localL localR n true t l rr) x y
        have stateEq:(localR q (r y)).state=s:=by rw [h];rfl
        rw [stateEq] at m
        simp only [protocol,run,h,Tree.eval,length,Action.crossing,if_true]
        change (askR b _ _).eval x y=_ ∧1+length (askR b _ _) x y≤_
        constructor
        · exact m.1.trans sub.1
        · rw [m.2,Nat.mul_add,Nat.mul_one];have hs:=sub.2;omega
    · cases h:localL q (l x) with
      | halt a=>cases a <;> simp [protocol,run,Tree.eval,length,h,Action.crossing,Action.decision]
      | send s v=>
        let ll:=fun x=>(localL q (l x)).memory (l x)
        have sub:=ih false s ll r
        have llX:ll x=v:=by simp [ll,h,Action.memory]
        rw [llX] at sub
        have m:=left b (fun x=>(localL q (l x)).state) (fun t=>protocol localL localR n false t ll r) x y
        have stateEq:(localL q (l x)).state=s:=by rw [h];rfl
        rw [stateEq] at m
        simp only [protocol,run,h,Tree.eval,length,Action.crossing,if_true]
        change (askL b _ _).eval x y=_ ∧1+length (askL b _ _) x y≤_
        constructor
        · exact m.1.trans sub.1
        · rw [m.2,Nat.mul_add,Nat.mul_one];have hs:=sub.2;omega

#print axioms left
#print axioms right
#print axioms simulated
end Paper7.PrivateMessages
