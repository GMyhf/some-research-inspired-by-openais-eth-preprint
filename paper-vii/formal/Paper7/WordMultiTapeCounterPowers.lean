import Paper7.WordMultiTapeCounterBounds
import Paper7.WordMultiTapeUnaryProgram

/-! A fixed ordinary counter routine obtains the number of mask rows
from the genuine unary width. Each doubling is a restored physical
copy followed by a physical transfer. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Powers

def bank (w remaining value copied_ : ℕ) (os : List Z) : Store Z 5:=⟨![w,remaining,value,copied_,0],os⟩
def twice : Stmt Z 5:=.seq (copyAdd 2 3 4) (move 3 2)
def body : Stmt Z 5:=.seq twice (.dec 1)
def program : Stmt Z 5:=.seq (copyAdd 0 1 4) (.seq (.inc 2) (.loop 1 body))

theorem double (w j v : ℕ) (os : List Z) :
    Does twice (bank w j v 0 os) (10*v+3) (bank w j (2*v) 0 os):=by
  let s:=bank w j v 0 os
  have cp:=copied s 2 3 4 (by decide) (by decide) (by decide) rfl
  have first_ : s.set 3 (s.reg 3+s.reg 2)=bank w j v v os:=by
    apply Store.extensional
    · intro i;fin_cases i <;> simp [s,bank,Store.set,update]
    · rfl
  rw [first_] at cp
  have mv:=moved (bank w j v v os) 3 2 (by decide)
  have last : ((bank w j v v os).set 3 0).set 2 ((bank w j v v os).reg 2+(bank w j v v os).reg 3)=bank w j (2*v) 0 os:=by
    apply Store.extensional
    · intro i;fin_cases i <;> simp [bank,Store.set,update];omega
    · rfl
  rw [last] at mv
  have time : 7*s.reg 2+2+(3*(bank w j v v os).reg 3+1)=10*v+3:=by change 7*v+2+(3*v+1)=_;omega
  exact time ▸ Does.seq cp mv

theorem raised (w : ℕ) (os : List Z) :
    ∃t,t≤7*w+3+((10*2^w+5)*w+1) ∧ Does program (bank w 0 0 0 os) t (bank w 0 (2^w) 0 os):=by
  let path:=fun j=>bank w j (2^(w-j)) 0 os
  have step_ (j : ℕ) (h : j<w) : ∃t,t≤10*2^w+4 ∧ Does body (path (j+1)) t (path j):=by
    let x:=2^(w-(j+1))
    let s:=bank w (j+1) (2*x) 0 os
    have dec : Does (.dec 1) s 1 (s.set 1 (s.reg 1-1)):=Does.dec ..
    have eq : 2*x=2^(w-j):=by dsimp [x];rw [show w-j=(w-(j+1))+1 from by omega,pow_succ,Nat.mul_comm]
    have last : s.set 1 (s.reg 1-1)=path j:=by
      apply Store.extensional
      · intro i;fin_cases i <;> simp [s,path,bank,Store.set,update,eq]
      · rfl
    rw [last] at dec
    have b : x≤2^w:=Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
    exact ⟨_,by omega,Does.seq (double w (j+1) x os) dec⟩
  obtain ⟨t,ht,r⟩:=bounded_countdown 1 body path w (10*2^w+4) (fun _ _=>rfl) step_
  have start_:=copied (bank w 0 0 0 os) 0 1 4 (by decide) (by decide) (by decide) rfl
  have one : (bank w 0 0 0 os).set 1 ((bank w 0 0 0 os).reg 1+(bank w 0 0 0 os).reg 0)=bank w w 0 0 os:=by
    apply Store.extensional
    · intro i;fin_cases i <;> simp [bank,Store.set,update]
    · rfl
  rw [one] at start_
  let S:=bank w w 0 0 os
  have inc_ : Does (.inc 2) S 1 (S.set 2 (S.reg 2+1)):=Does.inc ..
  have initial_ : S.set 2 (S.reg 2+1)=path w:=by
    apply Store.extensional
    · intro i;fin_cases i <;> simp [S,path,bank,Store.set,update]
    · rfl
  rw [initial_] at inc_
  have terminal : path 0=bank w 0 (2^w) 0 os:=by simp [path]
  rw [terminal] at r
  refine ⟨_,?_,Does.seq start_ (Does.seq inc_ r)⟩
  change 7*w+2+(1+t)≤_
  rw [show 1+(10*2^w+4)=10*2^w+5 from by omega] at ht
  omega

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Powers
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Powers.raised
