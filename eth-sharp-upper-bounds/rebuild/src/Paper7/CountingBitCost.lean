import Paper7.CountingBitRun
import Paper7.CircuitOracleCountFee

/-! The actual full count procedure has one polynomial original-input
clock, including every index field, source rescan, oracle submission,
answer write, query erasure and temporary-head reset. -/
namespace Paper7.CircuitLanguages.Relativized.CountBits.Driver
open Counter ReductionLanguages

def rowBound (N : ℕ):=
  (CountBank.leadFee 0 N N+CountFee.headerBound (N+1))+1+(2*N+1)+1+
    ((2*(N+(N+1))+1)*10+1)+(2*N+4*(N+1)+4+2)
def envelope (m n : ℕ):=n+(n+2)^m+1
def total (m n : ℕ):=CountFee.initial m n+((n+2)^m+1)*(rowBound (envelope m n)+1)

theorem issue_bound (m : ℕ) (x : Input) (j N : ℕ) (input : x.1≤N) (index : j≤N):
    issue m x j≤rowBound N:=by
  have width : Fields.width j≤N+1:=(Nat.add_le_add_right (Nat.log2_le_self j) 1).trans (by omega)
  have small : BinaryCounter.fee j≤BinaryCounter.fee (N+1):=by
    unfold BinaryCounter.fee BinaryCounter.digitFee;gcongr <;> omega
  have heading : DynamicHeader.price j 0≤CountFee.headerBound (N+1):=by
    dsimp only [DynamicHeader.price,CountFee.headerBound,DynamicHeader.measureFee]
    gcongr <;> omega
  have lead : CountBank.leadFee 0 x.1 j≤CountBank.leadFee 0 N N:=by
    unfold CountBank.leadFee;gcongr
  unfold issue writerFee resetFee rowBound
  rw [CountBits.length]
  gcongr

theorem fee_bound (m : ℕ) (x : Input):fee m x≤total m x.1:=by
  let N:=envelope m x.1
  let T:=(x.1+2)^m
  have room : x.1≤N:=by unfold N envelope;omega
  have end_ : T≤N:=by unfold N envelope;omega
  have sum_ (j : ℕ) (limit : j≤T+1):spent m x j≤j*(rowBound N+1):=by
    induction j with
    | zero=>simp [spent]
    | succ j ih=>
      have one:=issue_bound m x j N room (by omega)
      have rest:=ih (by omega)
      rw [spent,Nat.succ_mul]
      omega
  have first : 2*x.1+1+1+CountBank.feeInit x.1 m+2≤CountFee.initial m x.1:=by
    have clock_:=PowerCounter.clock_bound (x.1+2) m (Nat.succ_pos _)
    unfold CountBank.feeInit CountFee.initial CountFee.clockBound
    omega
  exact Nat.add_le_add first (sum_ (T+1) le_rfl)

theorem polynomial (m : ℕ):PolyBound (total m):=by
  unfold total CountFee.initial CountFee.clockBound rowBound envelope CountBank.leadFee
    CountFee.headerBound DynamicHeader.measureFee BinaryCounter.fee BinaryCounter.digitFee
  repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow

#print axioms fee_bound
#print axioms polynomial
end Paper7.CircuitLanguages.Relativized.CountBits.Driver
