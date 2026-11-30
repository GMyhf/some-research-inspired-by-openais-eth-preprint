import Paper7.NativeRationalHeightCost
import Paper7.WordMultiTapeCounterPowers
import Paper7.WordMultiTapeCounterProducts
import Paper7.WordMultiTapeCounterPlacement

namespace Paper7.NativeRationalUnknownBudget
open WordSimulation WordSimulation.MultiTape CounterCode CounterCode.Stmt

def bank (δ M H power budget:ℕ) (os:List Z):Store Z 8:=⟨![δ,0,power,0,0,M,H,budget],os⟩
def powerLayout:MultiTape.Placement.Layout 5 8 where
  slot:=![0,1,2,3,4]
  lookup:=![some 0,some 1,some 2,some 3,some 4,none,none,none]
  lookup_slot:=by intro i;fin_cases i <;> rfl
  slot_lookup:=by intro j i;fin_cases j <;> fin_cases i <;> decide

def powerProgram:Stmt Z 8:=Stmt.Placement.rename powerLayout Powers.program
def program:Stmt Z 8:=.seq powerProgram
  (.seq (copyAdd 5 7 4) (.seq (productAdd 6 2 7 3 4) (.seq (.inc 7) (.inc 7))))
def powerFee (δ:ℕ):ℕ:=7*δ+3+((10*2^δ+5)*δ+1)
def fee (δ M H:ℕ):ℕ:=powerFee δ+(7*M+2)+(productTime H (2^δ)+2)

theorem power_state (δ M H p B:ℕ) (os:List Z):
    Stmt.Placement.fill powerLayout (bank δ M H 0 B os).reg (Powers.bank δ 0 p 0 os)=bank δ M H p B os:=by
  apply Store.extensional
  · intro i;fin_cases i <;> rfl
  · rfl

theorem powered (δ M H B:ℕ) (os:List Z):
    ∃t,t≤powerFee δ ∧ Does powerProgram (bank δ M H 0 B os) t (bank δ M H (2^δ) B os):=by
  obtain ⟨t,fee_,run_⟩:=Powers.raised δ os
  have actual:=Stmt.Placement.exact run_ powerLayout (bank δ M H 0 B os).reg
  rw [power_state,power_state] at actual
  exact ⟨t,fee_,actual⟩

theorem computed (δ M H:ℕ) (os:List Z):
    ∃t,t≤fee δ M H ∧ Does program (bank δ M H 0 0 os) t
      (bank δ M H (2^δ) (NativeRational.unknownHeight M δ H) os):=by
  obtain ⟨t,price,raised⟩:=powered δ M H 0 os
  let s:=bank δ M H (2^δ) 0 os
  have cp:=copied s (5:Fin 8) 7 4 (by decide) (by decide) (by decide) rfl
  have copied_:s.set 7 (s.reg 7+s.reg 5)=bank δ M H (2^δ) M os:=by
    apply Store.extensional
    · intro i;fin_cases i <;> simp [s,bank,Store.set,update]
    · rfl
  rw [copied_] at cp
  let a:=bank δ M H (2^δ) M os
  have mul_:=multiplied a (6:Fin 8) 2 7 3 4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
  let b:=a.set 7 (a.reg 7+a.reg 6*(a.reg 2+1))
  let c:=b.set 7 (b.reg 7+1)
  have first:Does (.inc 7) b 1 c:=Does.inc ..
  have last:Does (.inc 7) c 1 (c.set 7 (c.reg 7+1)):=Does.inc ..
  have final:c.set 7 (c.reg 7+1)=bank δ M H (2^δ) (NativeRational.unknownHeight M δ H) os:=by
    apply Store.extensional
    · intro i;fin_cases i <;> simp [c,b,a,bank,Store.set,update,NativeRational.unknownHeight]
      ring
    · rfl
  rw [final] at last
  refine ⟨t+(7*M+2)+(productTime H (2^δ)+2),by unfold fee;omega,?_⟩
  have all_:=Does.seq raised (Does.seq cp (Does.seq mul_ (Does.seq first last)))
  have tm:t+(7*M+2)+(productTime H (2^δ)+2)=
      t+(7*s.reg 5+2+(productTime (a.reg 6) (a.reg 2)+(1+1))):=by
    change t+(7*M+2)+(productTime H (2^δ)+2)=t+(7*M+2+(productTime H (2^δ)+(1+1)))
    omega
  exact tm ▸ all_

theorem charged (δ M H:ℕ):fee δ M H≤40*2^δ*(δ+M+H+1):=by
  have p:1≤2^δ:=Nat.one_le_pow δ 2 (by decide)
  unfold fee powerFee productTime
  nlinarith [Nat.mul_le_mul_right δ p,Nat.mul_le_mul_right M p,Nat.mul_le_mul_right H p]

end Paper7.NativeRationalUnknownBudget
#print axioms Paper7.NativeRationalUnknownBudget.computed
#print axioms Paper7.NativeRationalUnknownBudget.charged
