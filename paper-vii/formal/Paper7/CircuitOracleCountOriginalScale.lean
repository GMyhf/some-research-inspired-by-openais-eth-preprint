import Paper7.CircuitOracleCountFee

/-! The true branching clock bounds every changing count-bit index.
The payload is within the square of one constant times the original
integer square root, uniformly over all the queried digits. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CountFee
open CountDriver

def scale (m : Pr) := 3*(2*m.2.2.2+(CountBank.label m).length+5)
def coefficient (m : Pr) := (2*m.2.2.2+2)*scale m
def envelope (m : Pr) (n : ℕ) := 2^(coefficient m*(Fields.root 1 n+1))

theorem bounds (m : Pr) (n j : ℕ) (fits : j≤Payload.clock m n) :
    let N := envelope m n
    let a := (CountBank.label m).length
    let v := CountBank.payloadLen n a (Fields.width j)
    n≤N ∧ j≤N ∧ a≤N ∧ v≤N ∧ 2^(Fields.root 1 v)≤N := by
  let k := m.2.2.2
  let a := (CountBank.label m).length
  let s := Fields.root 1 n
  let B := Fields.width j
  let v := CountBank.payloadLen n a B
  let c := scale m
  let H := c*(s+1)
  let G := 2^H
  let N := envelope m n
  have cpos : 1≤c := by dsimp [c,scale];omega
  have ca : a≤c := by dsimp [a,c,scale];omega
  have s2 : n≤s^2 := (Fields.minima 1 n).1
  have base : n+3≤3*(s+1)^2 := by nlinarith only [s2,Nat.zero_le s]
  have header : B≤k*(n+3)+1 := by
    have u := CountDigits.width m n j fits
    have w : Fields.width (n+2)≤n+3 := Nat.add_le_add_right (Nat.log2_le_self _) 1
    exact u.trans (Nat.add_le_add_right (Nat.mul_le_mul_left k w) 1)
  have raw : v≤(2*k+a+5)*(n+3) := by
    dsimp only [v,CountBank.payloadLen]
    nlinarith only [header,Nat.zero_le (a*n),Nat.zero_le n,Nat.zero_le a]
  have vv : v≤c*(s+1)^2 := raw.trans (by
    calc
      (2*k+a+5)*(n+3)≤(2*k+a+5)*(3*(s+1)^2) := Nat.mul_le_mul_left _ base
      _=c*(s+1)^2 := by dsimp [c,scale,k,a];ring)
  have mult : c≤c^2 := by nlinarith only [Nat.mul_le_mul cpos cpos,Nat.mul_le_mul_left c cpos]
  have vp : v≤H^2 := vv.trans (by dsimp only [H];rw [mul_pow];exact Nat.mul_le_mul_right _ mult)
  have added : n+2≤H^2 := by
    have room : 3≤c^2 := by dsimp [c,scale];nlinarith
    dsimp only [H];rw [mul_pow]
    exact (show n+2≤3*(s+1)^2 by omega).trans (Nat.mul_le_mul_right _ room)
  have capRoot : Fields.root 1 v≤H := (Fields.minima 1 v).2 H vp
  have hg : H≤G := (Nat.lt_two_pow_self (n:=H)).le
  have power : N=2^((2*k+2)*H) := by simp [N,envelope,coefficient,H,c,k,s,Nat.mul_assoc]
  have square : G^2≤N := by
    rw [power,show G^2=2^(H*2) from (pow_mul 2 H 2).symm]
    apply Nat.pow_le_pow_right (by decide)
    have pos := Nat.mul_le_mul_right H (show 2≤2*k+2 by omega)
    simpa [Nat.mul_comm H 2] using pos
  have room : H^2≤N := (Nat.pow_le_pow_left hg 2).trans square
  have posG : 1≤G := Nat.one_le_two_pow
  have gcap : G≤N := (show G≤G^2 by nlinarith only [Nat.mul_le_mul_left G posG]).trans square
  have label : a≤H := ca.trans (Nat.le_mul_of_pos_right c (Nat.succ_pos _))
  have jcap : j≤N := by
    change j≤(n+2)^k at fits
    have big : (n+2)^k≤(G^2)^k := Nat.pow_le_pow_left (added.trans (Nat.pow_le_pow_left hg 2)) k
    apply (fits.trans big).trans
    rw [power,show (G^2)^k=2^((H*2)*k) from (congrArg (fun z : ℕ=>z^k) (pow_mul 2 H 2).symm).trans (pow_mul 2 (H*2) k).symm]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith only [Nat.zero_le H]
  exact ⟨(show n≤H^2 by omega).trans room,jcap,label.trans (hg.trans gcap),vp.trans room,(Nat.pow_le_pow_right (by decide) capRoot).trans gcap⟩

end Paper7.CircuitLanguages.Relativized.Counter.CountFee
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountFee.bounds
