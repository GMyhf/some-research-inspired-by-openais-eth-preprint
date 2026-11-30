import Paper7.NativeRationalUnknownBudget

namespace Paper7.NativeRationalUnknownBudget
open WordSimulation.MultiTape CounterCode CounterCode.Stmt

def print (z:Z):Stmt Z 8:=.seq program (emitUnary 7 z)
def printFee (δ M H:ℕ):ℕ:=fee δ M H+3*NativeRational.unknownHeight M δ H+1

theorem printed (δ M H:ℕ) (os:List Z) (z:Z):
    ∃t,t≤printFee δ M H ∧ Does (print z) (bank δ M H 0 0 os) t
      (bank δ M H (2^δ) 0 (os++List.replicate (NativeRational.unknownHeight M δ H) z)):=by
  obtain ⟨t,price,run_⟩:=computed δ M H os
  let s:=bank δ M H (2^δ) (NativeRational.unknownHeight M δ H) os
  have write_:=emitted s (7:Fin 8) z
  have last:({s.set 7 0 with out:=s.out++List.replicate (s.reg 7) z}:Store Z 8)=
      bank δ M H (2^δ) 0 (os++List.replicate (NativeRational.unknownHeight M δ H) z):=by
    apply Store.extensional
    · intro i;fin_cases i <;> simp [s,bank,Store.set,update]
    · rfl
  rw [last] at write_
  exact ⟨_,by unfold printFee;change t+(3*NativeRational.unknownHeight M δ H+1)≤_;omega,
    Does.seq run_ write_⟩

theorem print_charged (δ M H:ℕ):printFee δ M H≤64*2^δ*(δ+M+H+1):=by
  have before:=charged δ M H
  have p:1≤2^δ:=Nat.one_le_pow δ 2 (by decide)
  unfold printFee NativeRational.unknownHeight
  nlinarith [Nat.mul_le_mul_right δ p,Nat.mul_le_mul_right M p,Nat.mul_le_mul_right H p]

end Paper7.NativeRationalUnknownBudget
#print axioms Paper7.NativeRationalUnknownBudget.printed
#print axioms Paper7.NativeRationalUnknownBudget.print_charged
